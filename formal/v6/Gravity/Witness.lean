import Gravity.ReggeChain
import Mathlib.Tactic

/-! A formal missing-input witness: finite incidence, closure, rank and
calibration alone do not enforce curvature interpolation or a flat weak
limit. This is a witness against the incomplete interfaces, not a physical
counterexample to the manuscript's restricted Lorentzian geometric claims. -/
namespace SAQG.Sections.Gravity
open Lean.Grind SAQG.Gravity

def algebraicTet : Mesh (K:=Rat) (H:=Fin 4) (T:=Unit) where
  hinges := [0,1,2,3]
  hingesUnique := by decide
  allHinges := by decide
  faces := fun _ => ⟨0,1,2,3⟩
  facesUnique := by intro t; decide
  normal := fun _ i =>
    if i=0 then ⟨1,0,0,-1⟩ else if i=1 then ⟨0,1,0,-1⟩ else ⟨0,0,1,-1⟩
  registeredArea := fun _ => 1
  areaNe := by intro; decide
  charge := fun _ => 2
  areaClosed := by
    intro t i; fin_cases i <;> norm_num [Four.on,flux]
  weightClosed := by
    intro t i; fin_cases i <;> norm_num [Four.on,flux]
  shape := by
    intro t x y z h
    refine ⟨?_,?_,?_⟩
    · have f := h 0
      change x*1+y*0+z*0=0 at f; grind
    · have f := h 1
      change x*0+y*1+z*0=0 at f; grind
    · have f := h 2
      change x*0+y*0+z*1=0 at f; grind
  reference := 0
  referenceTet := ()
  referenceTouches := Or.inl rfl
  covered := fun i => ⟨(),by fin_cases i <;> norm_num [Four.Has]⟩
  connected := by intro t; cases t; exact FacePath.start

def algebraicWedges : Wedges (K:=Rat) (H:=Fin 4) (C:=Unit) where
  cells := [()]
  cellsUnique := by decide
  hasHinge := fun _ _ => True
  angle := fun _ h => if h=0 then 1 else 0
  zeroOutside := by intro c h impossible; exact False.elim (impossible trivial)

def algebraicSamples : SampledHistory (K:=Rat) where
  H := fun _ => Fin 4
  T := fun _ => Unit
  C := fun _ => Unit
  mesh := fun _ _ => algebraicTet
  wedges := fun _ _ => algebraicWedges
  test := fun _ _ _ => 1
  F := 1
  fixedGain := by intro n t; change (2:Rat)/1=2*1; grind

theorem algebraic_sample_action (n : Nat) (t : Rat) :
    algebraicSamples.action n t=2 := by
  change tot ([0,1,2,3] : List (Fin 4)) _=(2:Rat)
  simp only [algebraicSamples,algebraicTet,algebraicWedges,tot,Wedges.defect]
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  simp [h1,h2,h3]

theorem finite_data_not_flat_limit : ¬ converges (fun n => algebraicSamples.action n 0) 0 := by
  intro h
  obtain ⟨N,hn⟩ := h 1 (by decide)
  have hN := hn N (Nat.le_refl N)
  have hp : (algebraicSamples.action N 0)-0≤1 := hN.2
  rw [algebraic_sample_action] at hp
  grind
end SAQG.Sections.Gravity
