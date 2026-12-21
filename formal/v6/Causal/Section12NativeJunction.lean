import Causal.Section12TrueTiltedAction
import Causal.Section12SlopeWardCap
/-! No geometric Ward condition is postulated: arbitrary two small slopes,
two independent positive widths, all four coordinates of all three tips and
a common physical perturbation obey the native matched action Hessian. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 700000
abbrev JunctionArgs := CutSlopes×(ℝ×ℝ)
def baseJunction : JunctionArgs := (((2,0),(0,0)),(0,0))
def leftStepArg (J : JunctionArgs) : StepArgs :=
  (((J.1.1.1-J.2.1,J.1.1.2-J.2.1*J.1.2.1),J.1.2.1),J.2.1)
def rightStepArg (J : JunctionArgs) : StepArgs := ((J.1.1,J.1.2.2),J.2.2)
def leftWardStep (J : JunctionArgs) (Q : ℝ) (u v : TipDirections) : TiltStep :=
  ⟨J.1.1.1-J.2.1,J.1.1.1,J.1.1.2-J.2.1*J.1.2.1,J.1.1.2,Q,u,v⟩
def rightWardStep (J : JunctionArgs) (Q : ℝ) (v w : TipDirections) : TiltStep :=
  forwardTiltStep (rightStepArg J).1 J.2.2 Q v w

theorem left_forward_eq (J : JunctionArgs) (Q : ℝ) (u v : TipDirections) :
    forwardTiltStep (leftStepArg J).1 J.2.1 Q u v=leftWardStep J Q u v := by
  simp [forwardTiltStep,leftWardStep,leftStepArg]

theorem common_native_branches : ∀ᶠ J : JunctionArgs in 𝓝 baseJunction,0<J.2.1→0<J.2.2→
    ∀ Q : ℝ,∀ u v w : TipDirections,TiltRegular (leftWardStep J Q u v) ∧ TiltRegular (rightWardStep J Q v w) := by
  have L : Tendsto leftStepArg (𝓝 baseJunction) (𝓝 collapsedStep) := by
    have C : Continuous leftStepArg := by unfold leftStepArg;fun_prop
    have E : leftStepArg baseJunction=collapsedStep := by norm_num [leftStepArg,baseJunction,collapsedStep]
    exact E ▸ C.continuousAt
  have R : Tendsto rightStepArg (𝓝 baseJunction) (𝓝 collapsedStep) := (show Continuous rightStepArg by unfold rightStepArg;fun_prop).continuousAt
  filter_upwards [L.eventually regular_tilted_step,R.eventually regular_tilted_step] with J l r W V Q u v w
  exact ⟨left_forward_eq J Q u v ▸ l W Q u v,r V Q v w⟩

theorem actual_native_junction : ∀ᶠ J : JunctionArgs in 𝓝 baseJunction,0<J.2.1→0<J.2.2→
    ∀ Q c : ℝ,∀ u v w : TipDirections,∀ α β : RegisteredOpenHinge→ℝ,
    (∀ e,α (.new e)+β (.old e)=0)→∀ p q : NorthLengthVariation,
    oppositeCapFixedProbe true p→ oppositeCapFixedProbe false q→
    (∀ i,northLengthChange p .new (.shell i)=northLengthChange q .old (.shell i))→
    let D:=leftWardStep J Q u v;let E:=rightWardStep J Q v w
    actualHeightHessian c α D.table D.variation p+actualHeightHessian c β E.table E.variation q=0 := by
  have T : Tendsto Prod.fst (𝓝 baseJunction) (𝓝 (((2,0),(0,0)):CutSlopes)) := continuous_fst.continuousAt
  filter_upwards [common_native_branches,T.eventually actual_two_slope_ward_caps] with J I C W V Q c u v w α β a p q P R K
  let D:=leftWardStep J Q u v;let E:=rightWardStep J Q v w
  have ⟨d,f⟩:=I W V Q u v w
  have s : sidesShare D E := ⟨rfl,rfl,rfl,rfl⟩
  apply true_tilted_junction s d f c α β _ p q P R K
  intro e;filter_upwards [C J.2.1 J.2.2 W V Q u v w α β] with t h
  exact (h e).trans (a e)

#print axioms common_native_branches
#print axioms actual_native_junction
end
end SAQG.Causal.FacetTransport
