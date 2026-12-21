import Gravity.Section09HamiltonTameRightInverse
import Gravity.Section09HamiltonPhysicalTarget
import Gravity.Section09MovingTargetCutoff
import Gravity.Section09MovingFilledResponse

/-! Split the eleven target rows *before* the native differential
operator. The scalar is evaluated at the original output site, and
moves together with the metric when taking the inverse pullback.
No differentiation of a cutoff-multiplied completed solution is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Filter
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

abbrev PhysicalTarget (F : Type*) [AddCommGroup F] [Module ℝ F] [UniformSpace F] :=
  RealTorusCinf HamiltonPhysicalRow F

/-- A fixed smooth genuine scalar section of the same auxiliary torus. -/
structure PhysicalTargetWeight where
  value : TorusCover→ℝ
  smooth : ContDiff ℝ ∞ value
  periodic : ∀ x k,value (x+torusLattice k)=value x

def weightedTargetValue (T : PhysicalTarget F) (w : PhysicalTargetWeight) (k : F) :
    TorusCover→HamiltonPhysicalRow→ℝ := fun q=>w.value q • T.read k q

theorem weightedTargetValue_periodic (T : PhysicalTarget F) (w : PhysicalTargetWeight) (k : F) :
    ∀ x l,weightedTargetValue T w k (x+torusLattice l)=weightedTargetValue T w k x := by
  intro x l
  simp only [weightedTargetValue,w.periodic,T.periodic]

private def weightedTarget (T : PhysicalTarget F) (w : PhysicalTargetWeight) (k : F) : F :=
  Classical.choose (T.realizesAll (weightedTargetValue T w k)
    (w.smooth.smul (T.smooth k)) (weightedTargetValue_periodic T w k))

private theorem weightedTarget_read (T : PhysicalTarget F) (w : PhysicalTargetWeight) (k : F) :
    T.read (weightedTarget T w k)=weightedTargetValue T w k :=
  Classical.choose_spec (T.realizesAll (weightedTargetValue T w k)
    (w.smooth.smul (T.smooth k)) (weightedTargetValue_periodic T w k))

/-- Multiplication of the prescribed actual eleven rows is linear,
constructed in the adopted space of smooth sections via its own
readback, without a premise that a chosen weighted section exists. -/
def physicalTargetMultiplier (T : PhysicalTarget F) (w : PhysicalTargetWeight) :
    F→ₗ[ℝ]F where
  toFun := weightedTarget T w
  map_add' a b := by
    apply T.separate
    rw [weightedTarget_read,map_add,weightedTarget_read,weightedTarget_read]
    ext x i
    simp only [weightedTargetValue,map_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' c a := by
    apply T.separate
    rw [weightedTarget_read,map_smul,weightedTarget_read]
    ext x i
    simp only [weightedTargetValue,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem original_eleven_target_split_read (T : PhysicalTarget F) (w : PhysicalTargetWeight)
    (k : F) (q : TorusCover) (r : HamiltonPhysicalRow) :
    T.read (physicalTargetMultiplier T w k) q r=w.value q*T.read k q r := by
  exact congrFun (congrFun (weightedTarget_read T w k) q) r

def decodePhysicalTargetField (T : PhysicalTarget F) (k : F) : TorusCover→MaterialSmallMatrix×ℝ :=
  fun q=>decodeHamiltonPhysical (T.read k q)

theorem original_eleven_target_split_decodes_native_pair
    (T : PhysicalTarget F) (w : PhysicalTargetWeight) (k : F) (q : TorusCover) :
    decodePhysicalTargetField T (physicalTargetMultiplier T w k) q =
      w.value q • decodePhysicalTargetField T k q := by
  apply Prod.ext
  · ext i j
    fin_cases i <;> fin_cases j <;> exact original_eleven_target_split_read T w k q _
  · exact original_eleven_target_split_read T w k q none

/-- Each supplied local native solve consumes only its weighted
increment, before any metric pullback or material/mark derivative. -/
def physicalSplitInverse {n : ℕ} (T : PhysicalTarget F)
    (weight : Fin n→PhysicalTargetWeight) (localR : Fin n→E→F→ₗ[ℝ]E)
    (exterior : E→F→ₗ[ℝ]E) (x : E) : F→ₗ[ℝ]E :=
  exterior x + ∑ j, (localR j x).comp (physicalTargetMultiplier T (weight j))

omit [UniformSpace E] in
/-- Finite gluing of actual differential responses. The linearity is
in the differentiated operator D, not in the filled nonlinear map.
The local response and exterior response are checked independently
on the same ten physical metric entries and one scalar mark. -/
theorem original_Hamilton_eleven_split_right_inverse {n : ℕ}
    (T : PhysicalTarget F) (weight : Fin n→PhysicalTargetWeight)
    (χ : TorusCover→ℝ) (partition : ∀ q,χ q≠0→∑ j,(weight j).value q=1)
    (U : Set E) (D : E→E→ₗ[ℝ]F) (localR : Fin n→E→F→ₗ[ℝ]E)
    (exterior : E→F→ₗ[ℝ]E)
    (localRows : ∀ x∈U,∀ k j q r,
      T.read (D x (localR j x (physicalTargetMultiplier T (weight j) k))) q r =
        χ q*T.read (physicalTargetMultiplier T (weight j) k) q r)
    (exteriorRows : ∀ x∈U,∀ k q r,
      T.read (D x (exterior x k)) q r=(1-χ q)*T.read k q r) :
    ∀ x∈U,∀ k,D x (physicalSplitInverse T weight localR exterior x k)=k := by
  intro x hx k
  apply T.separate
  funext q r
  simp only [physicalSplitInverse,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    map_add,map_sum,Pi.add_apply,Finset.sum_apply]
  rw [exteriorRows x hx]
  have inner :
      (∑ j,T.read (D x (localR j x (physicalTargetMultiplier T (weight j) k))) q r) =
        χ q*(∑ j,(weight j).value q)*T.read k q r := by
    simp only [localRows x hx,original_eleven_target_split_read,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [inner]
  by_cases hc : χ q=0
  · simp [hc]
  · rw [partition q hc]
    ring

#print axioms original_eleven_target_split_read
#print axioms original_eleven_target_split_decodes_native_pair
#print axioms original_Hamilton_eleven_split_right_inverse
end SAQG.Sections.Gravity.Hamilton09

