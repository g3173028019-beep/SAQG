import Gravity.Section09ActualCorrectionMovingMark
import Gravity.Section09ActualCorrectionLocalJoin
import Gravity.Section09ActualCorrectionMovingLift
import Gravity.MaterialActualTameNativeDecode
import Gravity.MaterialActualTameJointNative

/-! The variable-history physical lift, including the actual native
offset decoder and one directional mark derivative. Its zero-order
remaining axial multiplication does not increase forcing order three. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 1200
open Set Matrix Filter
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open MaterialLinearExpression
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def actualMovingRegisteredOffsetCoordinates (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (N : H→Fin 9→Tangent) (h : H→MaterialSmallMatrix) (q : H) : FieldOffsets :=
  let F := movingLaboratory p∘X
  let U := movingU p∘X
  let Ui := movingInv p∘X
  let C := fun x=>actualMaterialMissingArray p.κ F U Ui x d (N x)
  decodedOffsetLift p (X q) (actualMaterialLocalMetricTest p.κ F U Ui d N C h q)

def actualMovingRegisteredDecodedMetricExpression (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (N : H→Fin 9→Tangent) (i : Fin 13) : MaterialMetricExpression H :=
  let F := movingLaboratory p∘X
  let U := movingU p∘X
  let Ui := movingInv p∘X
  let C := fun x=>actualMaterialMissingArray p.κ F U Ui x d (N x)
  finSum 13 (fun j=>.scale (fun x=>(offsetDecodedMatrix p (X x))⁻¹ i j)
    (actualMetricScalarLiftExpression p.κ F U Ui d N C (actualTameNativeReading j)))

theorem original_actual_moving_registered_decoded_metric_expression_exact
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (h : H→MaterialSmallMatrix) (q : H)
    (hg : ∀ᶠ x in 𝓝 q,(actualMaterialGramArray p.κ (movingLaboratory p∘X)
      (movingU p∘X) (movingInv p∘X) d x).det≠0)
    (i : Fin 13) :
    eval (actualMetricJetSlots h) (actualMovingRegisteredDecodedMetricExpression p X d N i) q =
      actualMovingRegisteredOffsetCoordinates p X d N h q i := by
  simp only [actualMovingRegisteredDecodedMetricExpression,eval_finSum,eval,
    original_actual_metric_lift_expression_exact _ _ _ _ _ _ _ _ _ _ hg,
    actualTameNativeReading_eval,actualMovingRegisteredOffsetCoordinates,decodedOffsetLift,Matrix.mulVec,dotProduct]

theorem original_actual_moving_registered_decoded_metric_expression_order
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (i : Fin 13) :
    order (actualMovingRegisteredDecodedMetricExpression p X d N i)≤2 :=
  order_finSum_le _ _ _ (fun _=>original_actual_metric_lift_expression_order _ _ _ _ _ _ _ _)

def profileNativeMarkReadoutAST (A : Fin 13→MaterialMetricExpression H)
    (S P : H→MovingInput→L[ℝ]ℝ) (dy : H) : MaterialMetricExpression H :=
  .add (finSum 13 fun i=>.scale (fun x=>S x (actualTameMarkBasis i)) (A i))
    (finSum 13 fun i=>.scale (fun x=>P x (actualTameMarkBasis i)) (.diff dy (A i)))

def actualMovingRegisteredMarkReadoutExpression (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (N : H→Fin 9→Tangent) : MaterialMetricExpression H :=
  profileNativeMarkReadoutAST (actualMovingRegisteredDecodedMetricExpression p X d N)
    (actualMovingMarkS p X (d 3)) (actualMovingMarkP p X (d 3)) (d 3)

private theorem profileNativeMarkReadoutAST_exact
    (h : (Fin 4×Fin 4)→H→ℝ) (A : Fin 13→MaterialMetricExpression H)
    (V : H→FieldOffsets) (S P : H→MovingInput→L[ℝ]ℝ) (dy q : H)
    (hv : DifferentiableAt ℝ V q) (E : ∀ i, eval h (A i) =ᶠ[𝓝 q] (fun x=>V x i)) :
    eval h (profileNativeMarkReadoutAST A S P dy) q =
      S q (offsetDirection (V q))+P q (fderiv ℝ (fun x=>offsetDirection (V x)) q dy) := by
  have dA (i : Fin 13) : scalarPartial (eval h (A i)) dy q = fderiv ℝ V q dy i := by
    let Pᵢ : FieldOffsets→L[ℝ]ℝ := ContinuousLinearMap.proj i
    unfold scalarPartial
    rw [(E i).fderiv_eq]
    exact congrArg (fun L : H→L[ℝ]ℝ=>L dy) (Pᵢ.hasFDerivAt.comp q hv.hasFDerivAt).fderiv
  have DV : fderiv ℝ (fun x=>offsetDirection (V x)) q dy = offsetDirection (fderiv ℝ V q dy) :=
    congrArg (fun L : H→L[ℝ]MovingInput=>L dy)
      ((ContinuousLinearMap.inr ℝ Spacetime FieldOffsets).hasFDerivAt.comp q hv.hasFDerivAt).fderiv
  simp only [profileNativeMarkReadoutAST,eval,eval_finSum,fun i=>(E i).eq_of_nhds,dA]
  rw [DV,actual_tame_mark_basis_linear,actual_tame_mark_basis_linear]

theorem original_actual_moving_registered_mark_readout_expression_order
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (N : H→Fin 9→Tangent) :
    order (actualMovingRegisteredMarkReadoutExpression p X d N)≤3 := by
  apply max_le
  · exact order_finSum_le _ _ _ (fun i=>
      (original_actual_moving_registered_decoded_metric_expression_order p X d N i).trans (by decide))
  · exact order_finSum_le _ _ _ (fun i=>
      Nat.succ_le_succ (original_actual_moving_registered_decoded_metric_expression_order p X d N i))

theorem original_actual_moving_registered_mark_readout_expression_exact
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (h : H→MaterialSmallMatrix)
    {O : Set H} (hO : IsOpen O) {q : H} (hq : q∈O)
    (hg : ∀ x∈O,(actualMaterialGramArray p.κ (movingLaboratory p∘X)
      (movingU p∘X) (movingInv p∘X) d x).det≠0)
    (hv : DifferentiableAt ℝ (actualMovingRegisteredOffsetCoordinates p X d N h) q) :
    eval (actualMetricJetSlots h) (actualMovingRegisteredMarkReadoutExpression p X d N) q =
      actualMovingMarkResponse p X (fun x=>offsetDirection (actualMovingRegisteredOffsetCoordinates p X d N h x)) (d 3) q := by
  apply profileNativeMarkReadoutAST_exact _ _ _ _ _ _ _ hv
  intro i
  filter_upwards [show ∀ᶠ x in 𝓝 q,x∈O from hO.mem_nhds hq] with x hx
  exact original_actual_moving_registered_decoded_metric_expression_exact p X d N h x
    (by filter_upwards [show ∀ᶠ y in 𝓝 x,y∈O from hO.mem_nhds hx] with y hy using hg y hy) i

theorem actualMovingRegisteredOffset_is_offsetCoordinates
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (h : H→MaterialSmallMatrix) :
    actualMovingRegisteredOffset p X d N h=fun q=>offsetDirection
      (actualMovingRegisteredOffsetCoordinates p X d N h q) := rfl

theorem actualMovingRegisteredMetric_is_previous_profile_specialization
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (R : Fin 9→Tangent)
    (h : H→MaterialSmallMatrix) :
    actualMovingRegisteredOffsetCoordinates p X d (nativeCorrectionProjectedProfile p X d (fun _=>R)) h=
      actualMovingMetricOffsetCoordinates p X d R h := rfl

#print axioms actualMovingRegisteredOffset_is_offsetCoordinates
#print axioms actualMovingRegisteredMetric_is_previous_profile_specialization
#print axioms original_actual_moving_registered_decoded_metric_expression_exact
#print axioms original_actual_moving_registered_decoded_metric_expression_order
#print axioms original_actual_moving_registered_mark_readout_expression_exact
#print axioms original_actual_moving_registered_mark_readout_expression_order
end SAQG.Sections.Gravity.MaterialGramConnection
