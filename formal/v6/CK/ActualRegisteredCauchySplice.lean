import CK.ActualOrdinaryLaunchAnchor
/-! Assemble the exact jointly analytic and registered Cauchy inputs
from the previous physical history and the selected physical velocity,
without treating the laboratory anchor as a second free input. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1024

def nextCauchyAngularDeck (u : JointTransverse) : JointTransverse :=
  ((u.1.1,u.1.2.1,u.1.2.2+2*Real.pi),u.2)

theorem native_incoming_slice_commutes_with_actual_angle_turn (σ : Equiv.Perm (Fin 3)) (x : JointTransverse) :
    incomingParameterSlice σ (nextCauchyAngularDeck x)=ParameterCircle.deck (incomingParameterSlice σ x) := rfl

theorem exact_incoming_position_respects_native_return (σ : Equiv.Perm (Fin 3))
    (prior : JointLift→MovingInput) (x : JointTransverse)
    (H : prior (ParameterCircle.deck (incomingParameterSlice σ x))=registeredDeck (prior (incomingParameterSlice σ x))) :
    actualIncomingPosition σ prior (nextCauchyAngularDeck x)=registeredDeck (actualIncomingPosition σ prior x) := by
  unfold actualIncomingPosition Function.comp
  rw [native_incoming_slice_commutes_with_actual_angle_turn]
  exact H

theorem original_incoming_position_and_velocity_form_native_Cauchy_splice
    (p : ChartParameters) (σ : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput)
    (v : JointTransverse→FieldOffsets) (u : Spacetime) (x : JointTransverse)
    (P : AnalyticAt ℝ prior (incomingParameterSlice σ x))
    (V : AnalyticAt ℝ v x)
    (Sd : prior (ParameterCircle.deck (incomingParameterSlice σ x))=registeredDeck (prior (incomingParameterSlice σ x)))
    (Vd : v (nextCauchyAngularDeck x)=originalRegisteredOffsetTwist (v x))
    (F : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (actualIncomingPosition σ prior x))
    (Fd : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (registeredDeck (actualIncomingPosition σ prior x)))
    (D : (offsetDecodedMatrix p (actualIncomingPosition σ prior x)).det≠0)
    (Dd : (offsetDecodedMatrix p (registeredDeck (actualIncomingPosition σ prior x))).det≠0) :
    let a:=actualIncomingPosition σ prior
    let b:=fun w=>nativeOrdinaryLaunchVelocity p (a w) u (v w)
    AnalyticAt ℝ a x ∧ AnalyticAt ℝ b x ∧
      a (nextCauchyAngularDeck x)=registeredDeck (a x) ∧
      b (nextCauchyAngularDeck x)=registeredDeckRate (b x) ∧ (b x).1=u ∧
      actualChartVelocity p (a x) (b x)=actualChartVelocity p (a x) (offsetDirection (v x)) := by
  intro a b
  have A := actual_incoming_joint_position_is_analytic σ prior x P
  have E : a (nextCauchyAngularDeck x)=registeredDeck (a x) := exact_incoming_position_respects_native_return σ prior x Sd
  have B : AnalyticAt ℝ b x := actual_native_ordinary_launch_velocity_is_analytic p a v u x A V F D
  have J : b (nextCauchyAngularDeck x)=registeredDeckRate (b x) := by
    change nativeOrdinaryLaunchVelocity p (a (nextCauchyAngularDeck x)) u (v (nextCauchyAngularDeck x))=registeredDeckRate (b x)
    rw [E,Vd]
    exact actual_native_ordinary_launch_obeys_registered_return p (a x) u (v x) F Fd D Dd
  exact ⟨A,B,E,J,actual_native_ordinary_launch_realizes_physical_target p (a x) u (v x) F.compact D⟩

#print axioms native_incoming_slice_commutes_with_actual_angle_turn
#print axioms exact_incoming_position_respects_native_return
#print axioms original_incoming_position_and_velocity_form_native_Cauchy_splice
end
end SAQG.Sections.Gravity.MaterialExterior
