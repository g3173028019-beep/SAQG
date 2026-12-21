import Uniform9Germ
/-! Readouts of the physical normal tensors. The last three columns vanish
on the reference cut. Each is divided by the same amplitude, including
its spatial and time components. -/
open Matrix Filter Set Asymptotics
open scoped BigOperators Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
set_option autoImplicit false
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

open S09 (Launch Preparation)
attribute [local irreducible] movingLaboratory movingU movingInv
variable {p : ChartParameters}
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]


variable {n : ℕ} {ζ y : ℝ}

def Experiment.raw (a : Experiment p n y ζ H) (e : ℝ) (j : Fin 9) : Mat4 :=
  actualMaterialNormalTensor p.κ (movingLaboratory p ∘ a.X e) (movingU p ∘ a.X e)
    (movingInv p ∘ a.X e) a.q a.d (a.A e j)

def jetRead (n : ℕ) (ζ y : ℝ) (J : M3r) (j : Fin 3) : Mat4 :=
  Matrix.of fun i k => Fin.cases
    (Fin.cases (4 * sourceLeadingTimeForcing n ζ y j) (fun v => -2 * J j v) k)
    (fun u => Fin.cases (-2 * J j u) (fun _ => 0) k) i

theorem Experiment.raw_eq (a : Experiment p n y ζ H) (c : a.OnCut) (j : Fin 3) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ),
      let A := a.raw e (Fin.natAdd 6 j)
      A 0 0 = 4 * a.b.rhs (rankRef p y) n ζ y a.E e j ∧
      (∀ k : Fin 3, A 0 k.succ = -2 * a.b.mixed a.E e j k) ∧
      (∀ k : Fin 3, A k.succ 0 = -2 * a.b.mixed a.E e j k) ∧
      (∀ i k : Fin 3, A i.succ k.succ = 0) := by
  filter_upwards [c.initial] with e he
  obtain ⟨hf,htt,hm,hs⟩ := a.b.native_forms _ _ _ _ _ _ _ _ he.1 c.decoded
  dsimp only [raw,actualMaterialNormalTensor,Matrix.of_apply]
  simp only [he.2,htt,hm,hs]
  refine ⟨?_,fun _ => rfl,?_,?_⟩
  · unfold S09.Launch.rhs
    ring
  · intro k
    rw [raised_connection_torsion_free hf.lab hf.compact hf.inverse hf.inverseOn,hm]
    rfl
  · intro i k
    unfold S09.Launch.corrected
    rw [original_actual_corrected_normal_keeps_spatial_rows _ _ _ _ _ _ (c.stationary i k),
      c.normal,mul_zero]

theorem Experiment.last_scaled (a : Experiment p n y ζ H) (c : a.OnCut) (j : Fin 3)
    (i k : Fin 4) :
    Tendsto (fun e : ℝ => e⁻¹ * a.raw e (Fin.natAdd 6 j) i k)
      (𝓝[≠] (0:ℝ)) (𝓝 (jetRead n ζ y (a.b.mixedJet a.E) j i k)) := by
  have mt (v : Fin 3) := (S09.scalar_limit (f:=fun e => a.b.mixed a.E e j v)
    (a.b.mixed_jet a.E c.width j v)).const_mul (-2)
  have rt := (S09.scalar_limit (f:=fun e => a.b.rhs (rankRef p y) n ζ y a.E e j)
    (a.b.rhs_jet (rankRef p y) n ζ y c.base.1 c.decoded c.jet c.mark c.ck
      a.E c.width c.reciprocalX c.reciprocalZ j)).const_mul 4
  cases i using Fin.cases with
  | zero =>
    cases k using Fin.cases with
    | zero =>
      apply rt.congr'
      filter_upwards [a.raw_eq c j] with e he
      rw [he.1]
      ring
    | succ k =>
      apply (mt k).congr'
      filter_upwards [a.raw_eq c j] with e he
      rw [he.2.1 k]
      ring
  | succ i =>
    cases k using Fin.cases with
    | zero =>
      apply (mt i).congr'
      filter_upwards [a.raw_eq c j] with e he
      rw [he.2.2.1 i]
      ring
    | succ k =>
      change Tendsto _ _ (𝓝 (0:ℝ))
      apply tendsto_const_nhds.congr'
      filter_upwards [a.raw_eq c j] with e he
      rw [he.2.2.2 i k,mul_zero]

#print axioms Experiment.last_scaled

end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9

