import Gravity.MaterialActualTameMetricEstimate
import Gravity.MaterialActualDecodedJointMark

/-! Decode the exact physical metric lift in the same native thirteen
offset channels used by the registered mark, with no additional
derivative loss. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open MaterialLinearExpression

def actualTameNativeReading (i : Fin 13) : Tangent→L[ℝ]ℝ :=
  ((LinearMap.proj i).comp tangentReadingLinear).toContinuousLinearMap

theorem actualTameNativeReading_eval (i : Fin 13) (W : Tangent) :
    actualTameNativeReading i W=tangentReadings W i := rfl

def actualTameDecodedMetricExpression (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C : MovingInput→MaterialSmallMatrix)
    (i : Fin 13) : MaterialMetricExpression MovingInput :=
  finSum 13 fun j=>.scale (fun x=>(offsetDecodedMatrix p x)⁻¹ i j)
    (actualMetricScalarLiftExpression p.κ (movingLaboratory p) (movingU p) (movingInv p)
      d N C (actualTameNativeReading j))

theorem original_actual_tame_decoded_metric_expression_exact
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C h : MovingInput→MaterialSmallMatrix)
    (q : MovingInput) (hg : ∀ᶠ x in 𝓝 q,
      (actualMaterialGramArray p.κ (movingLaboratory p) (movingU p) (movingInv p) d x).det≠0)
    (i : Fin 13) :
    eval (actualMetricJetSlots h) (actualTameDecodedMetricExpression p d N C i) q =
      actualDecodedMaterialMetricTest p d N C h q i := by
  simp only [actualTameDecodedMetricExpression,eval_finSum,eval,
    original_actual_metric_lift_expression_exact _ _ _ _ _ _ _ _ _ _ hg,
    actualTameNativeReading_eval,actualDecodedMaterialMetricTest,decodedOffsetLift,Matrix.mulVec,dotProduct]

theorem original_actual_tame_decoded_metric_expression_order
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C : MovingInput→MaterialSmallMatrix) (i : Fin 13) :
    order (actualTameDecodedMetricExpression p d N C i)≤2 :=
  order_finSum_le _ _ _ (fun _=>original_actual_metric_lift_expression_order _ _ _ _ _ _ _ _)

private theorem readingAnalytic {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H→Tangent} {q : H} (h : AnalyticTangent f q) (i : Fin 13) :
    AnalyticAt ℝ (fun x=>tangentReadings (f x) i) q :=
  ((actualTameNativeReading i).analyticAt _).comp ((analyticAt_pi_iff.mpr h.1).prod h.2)

theorem original_actual_decoder_matrix_smooth (p : ChartParameters) (q : MovingInput)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) :
    MaterialSmoothRows (offsetDecodedMatrix p) q := by
  intro i j
  let e : FieldOffsets := Pi.single j 1
  have E (x : MovingInput) : offsetDecodedMatrix p x i j =
      tangentReadings (offsetTangentLinear p x e) i := by
    have R := congrFun (offsetDecodedMatrix_eval p x e) i
    have S : (offsetDecodedMatrix p x *ᵥ e) i=offsetDecodedMatrix p x i j := by
      unfold Matrix.mulVec dotProduct
      rw [Finset.sum_eq_single j]
      · simp [e]
      · intro a _ ha
        simp [e,ha]
      · simp
    exact S.symm.trans R
  simp only [E]
  have A := readingAnalytic (targetVelocity_analytic h.lab h.compact h.inverse (offsetDirection e)) i
  exact A.contDiffAt.of_le le_top

theorem original_actual_tame_decoded_metric_coefficients
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C : MovingInput→MaterialSmallMatrix)
    (i : Fin 13) (O : Set MovingInput)
    (aF : ∀ q∈O,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (dRank : ∀ q∈O,(offsetDecodedMatrix p q).det≠0)
    (hE : ∀ j,SmoothCoefficients O (actualMetricScalarLiftExpression p.κ (movingLaboratory p)
      (movingU p) (movingInv p) d N C (actualTameNativeReading j))) :
    SmoothCoefficients O (actualTameDecodedMetricExpression p d N C i) := by
  apply smoothCoefficients_finSum
  intro j
  exact ⟨fun q hq=>(((original_actual_decoder_matrix_smooth p q (aF q hq)).inv (dRank q hq))
    i j).contDiffWithinAt,hE j⟩

#print axioms original_actual_tame_decoded_metric_expression_exact
#print axioms original_actual_tame_decoded_metric_expression_order
#print axioms original_actual_decoder_matrix_smooth
#print axioms original_actual_tame_decoded_metric_coefficients
end SAQG.Sections.Gravity.MaterialGramConnection
