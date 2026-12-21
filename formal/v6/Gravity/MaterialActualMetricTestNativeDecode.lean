import Gravity.MaterialActualMetricRightInverseSupport
import Gravity.MaterialOffsetDecode

/-! Decode the explicit ten-metric-equation displacement back into the
same literal MovingInput offset coordinates used by the true first-jet
mark. No independent mark surrogate or invented additional transport. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
open Matrix
open scoped Topology Matrix Matrix.Norms.Operator BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection

open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder

private theorem mskZero : skewTraceless (0:M3) := by constructor <;> simp

private theorem mskAdd (A B : M3) (hA : skewTraceless A) (hB : skewTraceless B) :
    skewTraceless (A+B) :=
  ⟨by rw [Matrix.conjTranspose_add,hA.1,hB.1,neg_add],
    by rw [Matrix.trace_add,hA.2,hB.2,add_zero]⟩

private theorem mskScale (a : ℝ) (A : M3) (hA : skewTraceless A) :
    skewTraceless (a • A) := by
  constructor
  · rw [real_smul_matrix,Matrix.conjTranspose_smul,hA.1]
    simp only [Complex.star_def,Complex.conj_ofReal,smul_neg]
  · rw [Matrix.trace_smul,hA.2,smul_zero]

private theorem mskSum {I : Type*} (s : Finset I) (a : I→Tangent)
    (h : ∀ i∈s,skewTraceless (a i).2) : skewTraceless (∑ i∈s,a i).2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mskZero
  | insert i s ne ih =>
    rw [Finset.sum_insert ne]
    exact mskAdd _ _ (h i (Finset.mem_insert_self ..))
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

theorem original_actual_geometric_displacement_is_physical
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (ξ : H→Fin 4→ℝ) (h : H→MaterialSmallMatrix) (q : H)
    (ht : ∀ i,skewTraceless (targetVelocity F U Ui (d i) q).2)
    (hn : ∀ j,skewTraceless (N q j).2) :
    skewTraceless (actualMaterialGeometricDisplacement κ F U Ui d N ξ h q).2 := by
  have A : skewTraceless (∑ i,ξ q i • targetVelocity F U Ui (d i) q).2 :=
    mskSum Finset.univ _ (fun i _=>mskScale _ _ (ht i))
  let norm := actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h q
  have B : skewTraceless norm.2 := by
    unfold norm actualMaterialGeometricNormalCorrection actualMaterialNormalTest
    exact mskSum Finset.univ _ (fun j _=>mskScale _ _ (hn j))
  change skewTraceless ((∑ i,ξ q i • targetVelocity F U Ui (d i) q).2+norm.2)
  exact mskAdd _ _ A B

def actualDecodedMaterialMetricTest (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C h : MovingInput→MaterialSmallMatrix)
    (q : MovingInput) : FieldOffsets :=
  decodedOffsetLift p q
    (actualMaterialLocalMetricTest p.κ (movingLaboratory p) (movingU p) (movingInv p) d N C h q)

/-- The single actual Dg right-inverse field can be evaluated by the
source first-jet mark chart. This proof does not yet perform its axial
correction or transport physical probes across boundaries. -/
theorem original_actual_metric_test_decodes_in_same_mark_chart
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C h : MovingInput→MaterialSmallMatrix)
    (q : MovingInput) (hU : AnalyticAt ℝ (movingU p) q)
    (hN : ∀ j,skewTraceless (N q j).2) (hD : (offsetDecodedMatrix p q).det≠0) :
    offsetTangentLinear p q (actualDecodedMaterialMetricTest p d N C h q)=
      actualMaterialLocalMetricTest p.κ (movingLaboratory p) (movingU p) (movingInv p) d N C h q := by
  have body : skewTraceless
      (actualMaterialLocalMetricTest p.κ (movingLaboratory p) (movingU p) (movingInv p) d N C h q).2 := by
    unfold actualMaterialLocalMetricTest
    exact original_actual_geometric_displacement_is_physical p.κ (movingLaboratory p)
      (movingU p) (movingInv p) d N _ h q
        (fun i=>actual_moving_body_tangent p q (d i) hU) hN
  exact decoded_offset_lift_surjective p q _ hU body hD

#print axioms original_actual_geometric_displacement_is_physical
#print axioms original_actual_metric_test_decodes_in_same_mark_chart
end SAQG.Sections.Gravity.MaterialGramConnection
