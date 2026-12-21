import CK.ActualTemporalNativeCutReadout
import CK.HistoryTargetPullback
import CK.ActualTemporalGramCarry
import Gravity.MaterialActualMissingContractionArray
/-! Raw, unscaled native probe tensors are jointly analytic for a
genuine parameter-extended physical history and analytic carried
normal. Freezing the preparation commutes with the exact physical
second form and does not set any mixed derivatives to zero. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder ParameterCircle
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference
open Set Filter Matrix Metric ContinuousLinearMap
open scoped Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1650000

def physicalTemporalAxis : Fin 4→TX StageSpace :=
  Fin.cases evolutionAxis (fun i=>transverseAxis (temporalStages i))

def nativeRingParameterPoint (w : ℝ×ℝ) : TX JointTransverse :=
  fixedParameter (0,w.1,0,0) (0,angularCenter tOriginalOrder w.2)

theorem original_native_parameter_ring_point_analytic (w : ℝ×ℝ) :
    AnalyticAt ℝ nativeRingParameterPoint w := by
  change AnalyticAt ℝ (fun z : ℝ×ℝ => ((0:ℝ),(0,0,z.2),0,z.1,0,0)) w
  exact analyticAt_const.prod ((analyticAt_const.prod (analyticAt_const.prod analyticAt_snd)).prod
    (analyticAt_const.prod (analyticAt_fst.prod (analyticAt_const.prod analyticAt_const))))

theorem original_physical_second_form_commutes_with_frozen_preparation
    (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (k : PreparationParameters) (q : TX StageSpace) (v w : TX StageSpace)
    (AX : AnalyticAt ℝ X (fixedParameter k q))
    (P : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X (fixedParameter k q))) :
    secondForm (movingLaboratory p ∘ parameterFibre X k) (movingU p ∘ parameterFibre X k)
      (movingInv p ∘ parameterFibre X k) v w q =
    secondForm (movingLaboratory p ∘ X) (movingU p ∘ X) (movingInv p ∘ X)
      (fixedParameterLinear v) (fixedParameterLinear w) (fixedParameter k q) := by
  have F : AnalyticAt ℝ (parameterFibre X k) q := AnalyticAt.comp (f:=fixedParameter k) AX (fixed_parameter_analytic k q)
  have H := actual_native_history_second_form p v w F P
  have J := actual_native_history_second_form p (fixedParameterLinear v) (fixedParameterLinear w) AX P
  rw [H,J]
  unfold actualChartLowerSecond
  rw [parameter_fibre_second_partial k w v AX,parameter_fibre_partial k v AX.differentiableAt,
    parameter_fibre_partial k w AX.differentiableAt]
  rfl

theorem original_actual_frozen_ring_tensor_jointly_analytic
    (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (N : (ℝ×ℝ)→Tangent) (y : ℝ) (i j : Fin 4)
    (A : AnalyticAt ℝ X (nativeRingParameterPoint (0,y)))
    (F : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X (nativeRingParameterPoint (0,y))))
    (AN : AnalyticTangent N (0,y)) :
    AnalyticAt ℝ (fun z : ℝ×ℝ=>
      let Y:=parameterFibre X (0,z.1,0,0)
      actualMaterialNormalTensor p.κ (movingLaboratory p ∘ Y) (movingU p ∘ Y) (movingInv p ∘ Y)
        (0,angularCenter tOriginalOrder z.2) physicalTemporalAxis (N z) i j) (0,y) := by
  let q := nativeRingParameterPoint
  let B := secondForm (movingLaboratory p ∘ X) (movingU p ∘ X) (movingInv p ∘ X)
      (fixedParameterLinear (K:=PreparationParameters) (physicalTemporalAxis i))
      (fixedParameterLinear (K:=PreparationParameters) (physicalTemporalAxis j))
  have H := analytic_material_field_pulled_back A F
  have BA := secondForm_analytic H.lab H.compact H.inverse
    (fixedParameterLinear (K:=PreparationParameters) (physicalTemporalAxis i))
    (fixedParameterLinear (K:=PreparationParameters) (physicalTemporalAxis j))
  have Q := original_native_parameter_ring_point_analytic (0,y)
  have BJ : AnalyticTangent (B ∘ q) (0,y) :=
    ⟨fun k=>AnalyticAt.comp (f:=q) (BA.1 k) Q,AnalyticAt.comp (f:=q) BA.2 Q⟩
  have C := targetPair_analytic p.κ AN BJ
  refine ((analyticAt_const : AnalyticAt ℝ (fun _ : ℝ×ℝ=>(-2:ℝ)) (0,y)).mul C).congr ?_
  filter_upwards [Q.continuousAt.tendsto.eventually A.eventually_analyticAt,
    (A.comp (f:=nativeRingParameterPoint) Q).continuousAt.tendsto.eventually F.eventually] with z az fz
  change -2*targetPair p.κ (N z) (B (q z))=
    actualMaterialNormalTensor p.κ (movingLaboratory p ∘ parameterFibre X (0,z.1,0,0))
      (movingU p ∘ parameterFibre X (0,z.1,0,0)) (movingInv p ∘ parameterFibre X (0,z.1,0,0))
      (0,angularCenter tOriginalOrder z.2) physicalTemporalAxis (N z) i j
  unfold actualMaterialNormalTensor
  rw [Matrix.of_apply,original_physical_second_form_commutes_with_frozen_preparation p X
    (0,z.1,0,0) (0,angularCenter tOriginalOrder z.2) _ _ az fz]
  rfl

#print axioms original_native_parameter_ring_point_analytic
#print axioms original_physical_second_form_commutes_with_frozen_preparation
#print axioms original_actual_frozen_ring_tensor_jointly_analytic
end
end SAQG.Sections.Gravity.MaterialExterior
