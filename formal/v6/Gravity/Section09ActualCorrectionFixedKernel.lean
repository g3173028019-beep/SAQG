import Gravity.Section09ActualCorrectionCoefficientClosure
import Gravity.Section09ActualCorrectionDirectionalJetPair

/-! Fixed finite jet laws: their map and their nonsingular domain do not
depend on the iterated immersion, only on the chart. A shared law can
therefore be read on every active mask at once, unlike a pointwise
existential choice of coefficient. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietAnalyticChart

variable {H E A I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure FixedCorrectionKernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) where
  read : CorrectionJet E r → ℝ
  domain : Set (CorrectionJet E r)
  open_domain : IsOpen domain
  smooth : ContDiffOn ℝ ∞ read domain

namespace FixedCorrectionKernel

def Registers {r : ℕ} (K : FixedCorrectionKernel E r)
    (d : Fin 4→H) (X : H→E) (O : Set H) (f : H→ℝ) : Prop :=
  MapsTo (actualCorrectionDirectionalJet d r X) O K.domain ∧
    EqOn f (K.read ∘ actualCorrectionDirectionalJet d r X) O

def toCoefficient {r : ℕ} (K : FixedCorrectionKernel E r)
    {d : Fin 4→H} {X : H→E} {O : Set H} {f : H→ℝ}
    (R : K.Registers d X O f) : CorrectionCoefficientAtOrder d X f O r :=
  ⟨K.read,K.domain,K.open_domain,K.smooth,R.1,R.2⟩

def const (a : ℝ) : FixedCorrectionKernel E 0 :=
  ⟨fun _=>a,univ,isOpen_univ,contDiffOn_const⟩

theorem const_registers (a : ℝ) (d : Fin 4→H) (X : H→E) (O : Set H) :
    (const (E:=E) a).Registers d X O (fun _=>a) :=
  ⟨fun _ _=>mem_univ _,fun _ _=>rfl⟩

def liftOne {r : ℕ} (K : FixedCorrectionKernel E r) : FixedCorrectionKernel E (r+1) :=
  let V := correctionJetValue (E:=E) (r:=r)
  ⟨K.read ∘ V,V ⁻¹' K.domain,K.open_domain.preimage (correction_jet_value_smooth r).continuous,
    K.smooth.comp (correction_jet_value_smooth r).contDiffOn (fun _ h=>h)⟩

theorem liftOne_registers {r : ℕ} (K : FixedCorrectionKernel E r)
    {d : Fin 4→H} {X : H→E} {O : Set H} {f : H→ℝ}
    (R : K.Registers d X O f) : K.liftOne.Registers d X O f := by
  refine ⟨?_,?_⟩
  · intro q hq
    change correctionJetValue (actualCorrectionDirectionalJet d (r+1) X q)∈K.domain
    rw [original_actual_directional_jet_value]
    exact R.1 hq
  · intro q hq
    change f q=K.read (correctionJetValue (actualCorrectionDirectionalJet d (r+1) X q))
    rw [original_actual_directional_jet_value]
    exact R.2 hq

def liftTo {r : ℕ} (K : FixedCorrectionKernel E r) :
    (n : ℕ) → r≤n → FixedCorrectionKernel E n
  | 0, h => by have h' : r=0 := by omega
               subst r
               exact K
  | n+1, h => if e : r=n+1 then e ▸ K else (K.liftTo n (by omega)).liftOne

theorem liftTo_registers {r : ℕ} (K : FixedCorrectionKernel E r)
    {d : Fin 4→H} {X : H→E} {O : Set H} {f : H→ℝ}
    (R : K.Registers d X O f) (n : ℕ) (h : r≤n) :
    (K.liftTo n h).Registers d X O f := by
  induction n with
  | zero =>
    have e : r=0 := by omega
    subst r
    exact R
  | succ n ih =>
    unfold liftTo
    split
    next e => subst r; exact R
    next e => exact liftOne_registers _ (ih (by omega))

def multiply {r s : ℕ} (K : FixedCorrectionKernel E r) (L : FixedCorrectionKernel E s) :
    FixedCorrectionKernel E (max r s) :=
  let K' := K.liftTo _ (le_max_left r s)
  let L' := L.liftTo _ (le_max_right r s)
  ⟨fun u=>K'.read u*L'.read u,K'.domain∩L'.domain,K'.open_domain.inter L'.open_domain,
    (K'.smooth.mono inter_subset_left).mul (L'.smooth.mono inter_subset_right)⟩

theorem multiply_registers {r s : ℕ} (K : FixedCorrectionKernel E r)
    (L : FixedCorrectionKernel E s) {d : Fin 4→H} {X : H→E} {O : Set H} {f g : H→ℝ}
    (R : K.Registers d X O f) (S : L.Registers d X O g) :
    (K.multiply L).Registers d X O (fun q=>f q*g q) := by
  have R' := K.liftTo_registers R _ (le_max_left r s)
  have S' := L.liftTo_registers S _ (le_max_right r s)
  exact ⟨fun _ hq=>⟨R'.1 hq,S'.1 hq⟩,fun _ hq=>congrArg₂ (·*·) (R'.2 hq) (S'.2 hq)⟩

def takePartial {r : ℕ} (K : FixedCorrectionKernel E r) (i : Fin 4) :
    FixedCorrectionKernel E (r+1) :=
  ⟨correctionDifferentiateOuter K.read i,correctionJetValue ⁻¹' K.domain,
    K.open_domain.preimage (correction_jet_value_smooth r).continuous,
    original_correction_differentiate_outer_smooth r _ i K.open_domain K.smooth⟩

theorem partial_registers {r : ℕ} (K : FixedCorrectionKernel E r)
    {d : Fin 4→H} {X : H→E} {O : Set H} {f : H→ℝ}
    (R : K.Registers d X O f) (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O) (i : Fin 4) :
    (K.takePartial i).Registers d X O (scalarPartial f (d i)) := by
  refine ⟨?_,?_⟩
  · intro q hq
    change correctionJetValue (actualCorrectionDirectionalJet d (r+1) X q)∈K.domain
    rw [original_actual_directional_jet_value]
    exact R.1 hq
  · intro q hq
    have S := (K.smooth _ (R.1 hq)).contDiffAt (K.open_domain.mem_nhds (R.1 hq))
    exact (original_actual_correction_finite_jet_chain d X r i _ f hO hX R.2 hq
      (S.differentiableAt (by simp))).symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

def rebase {r : ℕ} (K : FixedCorrectionKernel E r) (P : E'→L[ℝ]E) :
    FixedCorrectionKernel E' r :=
  ⟨K.read ∘ correctionJetMap P,correctionJetMap P ⁻¹' K.domain,
    K.open_domain.preimage (correctionJetMap_smooth r P).continuous,
    K.smooth.comp (correctionJetMap_smooth r P).contDiffOn (fun _ h=>h)⟩

theorem rebase_registers {r : ℕ} (K : FixedCorrectionKernel E r) (P : E'→L[ℝ]E)
    {d : Fin 4→H} {X : H→E'} {O : Set H} {f : H→ℝ}
    (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O) (R : K.Registers d (P ∘ X) O f) :
    (K.rebase P).Registers d X O f := by
  have J := original_actual_directional_jet_map d X P r hO hX
  refine ⟨?_,?_⟩
  · intro q hq
    change correctionJetMap P (actualCorrectionDirectionalJet d r X q) ∈ K.domain
    rw [←show actualCorrectionDirectionalJet d r (P ∘ X) q=
      correctionJetMap P (actualCorrectionDirectionalJet d r X q) from J hq]
    exact R.1 hq
  · intro q hq
    change f q=K.read (correctionJetMap P (actualCorrectionDirectionalJet d r X q))
    rw [←show actualCorrectionDirectionalJet d r (P ∘ X) q=
      correctionJetMap P (actualCorrectionDirectionalJet d r X q) from J hq]
    exact R.2 hq

end FixedCorrectionKernel
#print axioms FixedCorrectionKernel.multiply_registers
#print axioms FixedCorrectionKernel.partial_registers
#print axioms FixedCorrectionKernel.rebase_registers
end SAQG.Sections.Gravity.MaterialGramConnection
