import Causal.Section12NativeJunction
import Causal.Section12MeasuredMatrices
/-! Full anchored ten-component endpoint constraint on adjacent nonparallel
steps, derived solely from their measured eleven-length Hessians. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 590000
def matrixAt (x y z r c : ℝ) (α : RegisteredOpenHinge→ℝ) :=
  tiltedMeasuredMatrix (lateralRegistration x y z r) x y c α
def matrixL (J : JunctionArgs) (c : ℝ) (α : RegisteredOpenHinge→ℝ) :=
  matrixAt (J.1.1.1-J.2.1) J.1.1.1 (J.1.1.2-J.2.1*J.1.2.1) J.1.1.2 c α
def matrixR (J : JunctionArgs) (c : ℝ) (β : RegisteredOpenHinge→ℝ) :=
  matrixAt J.1.1.1 (J.1.1.1+J.2.2) J.1.1.2 (J.1.1.2+J.2.2*J.1.2.2) c β

private theorem pole_step : ∀ᶠ A : StepArgs in 𝓝 collapsedStep,0<A.2→∀ c : ℝ,0<c→∀ α : RegisteredOpenHinge→ℝ,
    ∀ Q : ℝ,∀ u v : TipDirections,actualHeightHessian c α (forwardTiltStep A.1 A.2 Q u v).table northPoleImpulse northPoleImpulse≠0 := by
  have T : Tendsto originalArgs (𝓝 collapsedStep) (𝓝 tOrigin) := by
    have C : Continuous originalArgs := by unfold originalArgs;fun_prop
    have e : originalArgs collapsedStep=tOrigin := by norm_num [originalArgs,collapsedStep,tOrigin]
    exact e ▸ C.continuousAt
  filter_upwards [T.eventually native_pole_negative] with A H W c h α Q u v
  rw [forward_step_table]
  have X : (originalArgs A).1.1<(originalArgs A).1.2 := by simpa [originalArgs] using W
  exact (H X c h α).ne

theorem native_two_slopes_ten_ward : ∀ᶠ J : JunctionArgs in 𝓝 baseJunction,0<J.2.1→0<J.2.2→
    ∀ c : ℝ,0<c→∀ α β : RegisteredOpenHinge→ℝ,(∀ e,α (.new e)+β (.old e)=0)→
    ∀ u v w : CutCoordinates,u 4=v 4→v 4=w 4→middleStationary (matrixL J c α) (matrixR J c β) u v w := by
  have L : Tendsto leftStepArg (𝓝 baseJunction) (𝓝 collapsedStep) := by
    have C : Continuous leftStepArg := by unfold leftStepArg;fun_prop
    have E : leftStepArg baseJunction=collapsedStep := by norm_num [leftStepArg,baseJunction,collapsedStep]
    exact E ▸ C.continuousAt
  have R : Tendsto rightStepArg (𝓝 baseJunction) (𝓝 collapsedStep) := (show Continuous rightStepArg by unfold rightStepArg;fun_prop).continuousAt
  have p : ∀ᶠ J : JunctionArgs in 𝓝 baseJunction,0<J.1.1.1-J.2.1 :=
    (show Continuous (fun J : JunctionArgs=>J.1.1.1-J.2.1) by fun_prop).continuousAt.eventually
      (eventually_gt_nhds (by norm_num [baseJunction] : 0<baseJunction.1.1.1-baseJunction.2.1))
  filter_upwards [p,L.eventually pole_step,R.eventually pole_step,common_native_branches,actual_native_junction] with J X Lp Rp B H W V c h α β a u v w U S
  let D:=leftWardStep J (v 4) (wardTip u) (wardTip v)
  let E:=rightWardStep J (v 4) (wardTip v) (wardTip w)
  have N:=Lp W c h α (v 4) (wardTip u) (wardTip v)
  change actualHeightHessian c α (forwardTiltStep (leftStepArg J).1 J.2.1 (v 4) (wardTip u) (wardTip v)).table northPoleImpulse northPoleImpulse≠0 at N
  rw [left_forward_eq] at N
  have P:=Rp V c h β (v 4) (wardTip v) (wardTip w)
  have d:=B W V (v 4) (wardTip u) (wardTip v) (wardTip w)
  have m : 0<J.1.1.1 := by linarith
  exact ten_slot_native_split X.ne' m.ne' (add_pos m V).ne' U S α β d.1 d.2 N P
    (H W V (v 4) c (wardTip u) (wardTip v) (wardTip w) α β a)
#print axioms native_two_slopes_ten_ward
end
end SAQG.Causal.FacetTransport
