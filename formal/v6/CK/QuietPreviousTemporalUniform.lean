import CK.QuietPreviousTemporalPassive
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Analytic.Uniqueness
/-! Once the selected x-Cauchy data at a frozen zero-δ preparation
match the quiet germ, analytic uniqueness extends that equality over
the whole available connected native spatial tube, without shrinking
with the later temporal amplitude. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart
open Filter Set Matrix ContinuousLinearMap Metric
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 1024

theorem original_previous_x_quiet_germ_controls_entire_fixed_preparation_tube
    (F : ParameterStageRhs (Fin 2)) (a b : JointTransverse→MovingInput)
    (B : Set (ExtState JointTransverse MovingInput (Fin 2))) (f : JointLift→MovingInput)
    (y ρ : ℝ) (k : PreparationParameters) (Pρ : 0<ρ) (Pk : k∈ball 0 ρ)
    (H : ∀ q∈ball (0:Lateral×PreparationParameters) ρ×ˢ(univ:Set ℝ),
      AnalyticAt ℝ f q ∧ NativeParameterGood xOriginalOrder radialStages F a b B f q)
    (Q : nativeFrozenStage xOriginalOrder f k=ᶠ[𝓝 ((0:ℝ),angularCenter xOriginalOrder y)]quietXProfile) :
    Set.EqOn (nativeFrozenStage xOriginalOrder f k) quietXProfile
      ((nativeStageChart xOriginalOrder) '' (ball (0:Lateral) ρ×ˢ(univ:Set ℝ))) := by
  let C:=nativeStageChart xOriginalOrder
  let S:=ball (0:Lateral) ρ×ˢ(univ:Set ℝ)
  let U:=C '' S
  let X:=nativeFrozenStage xOriginalOrder f k
  have CO : IsPreconnected S := (isPreconnected_ball (x:=(0:Lateral)) (r:=ρ)).prod (isPreconnected_univ : IsPreconnected (univ:Set ℝ))
  have PU : IsPreconnected U := CO.image C C.continuous.continuousOn
  have Q0 : (0,angularCenter xOriginalOrder y)∈U := by
    refine ⟨((0:Lateral),y),⟨mem_ball_self Pρ,trivial⟩,?_⟩
    exact Prod.ext (stages_keep_initial_circle _ _) rfl
  have XA : AnalyticOnNhd ℝ X U := by
    intro w hw
    rcases hw with ⟨z,hz,rfl⟩
    have K : ((z.1,k),z.2)∈ball (0:Lateral×PreparationParameters) ρ×ˢ(univ:Set ℝ) := by
      refine ⟨?_,trivial⟩
      change max (dist z.1 0) (dist k 0)<ρ
      exact max_lt hz.1 Pk
    have J:=H _ K
    have F := actual_parameter_stage_physical_equation_and_trace xOriginalOrder radialStages F a b B f k z J.1 J.2
    exact F.1
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq XA (fun x _=>quietXProfile.analyticAt x) PU Q0 Q

#print axioms original_previous_x_quiet_germ_controls_entire_fixed_preparation_tube
end
end SAQG.Sections.Gravity.MaterialExterior
