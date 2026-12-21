import CK.JointLaunchCircle
import CK.QuietFrozenReference
import Gravity.MaterialCKActualParameterAnalytic
/-! Actual data handoff from one native joint CK stage to the next:
pull back the preceding solution on the literal next Cauchy slice,
read its actual spatial jets, and convert the selected physical
velocity into ordinary chart velocity with the prescribed affine
spacetime anchor. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialGramProjection
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024

def incomingParameterSlice (σ : Equiv.Perm (Fin 3)) : JointTransverse→L[ℝ]JointLift :=
  (nativeParameterChart σ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ JointTransverse)

def actualIncomingPosition (σ : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput) :
    JointTransverse→MovingInput := prior ∘ incomingParameterSlice σ

theorem actual_incoming_joint_position_is_analytic
    (σ : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput) (x : JointTransverse)
    (H : AnalyticAt ℝ prior (incomingParameterSlice σ x)) :
    AnalyticAt ℝ (actualIncomingPosition σ prior) x :=
  H.comp ((incomingParameterSlice σ).analyticAt x)

theorem actual_incoming_slice_is_exact_native_trace (σ : Equiv.Perm (Fin 3)) (x : JointTransverse) :
    nativeParameterChart σ (incomingParameterSlice σ x)=(0,x) :=
  (nativeParameterChart σ).apply_symm_apply (0,x)

theorem actual_incoming_first_spatial_partial
    (σ : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput) (x v : JointTransverse)
    (H : AnalyticAt ℝ prior (incomingParameterSlice σ x)) :
    fderiv ℝ (actualIncomingPosition σ prior) x v=
      fderiv ℝ prior (incomingParameterSlice σ x) (incomingParameterSlice σ v) := by
  have E := (H.differentiableAt.hasFDerivAt.comp x (incomingParameterSlice σ).hasFDerivAt).fderiv
  exact congrArg (fun M : JointTransverse→L[ℝ]MovingInput=>M v) E

theorem actual_incoming_second_spatial_partial
    (σ : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput) (x v w : JointTransverse)
    (H : AnalyticAt ℝ prior (incomingParameterSlice σ x)) :
    fderiv ℝ (fun y=>fderiv ℝ (actualIncomingPosition σ prior) y w) x v =
      fderiv ℝ (fun y=>fderiv ℝ prior y (incomingParameterSlice σ w))
        (incomingParameterSlice σ x) (incomingParameterSlice σ v) := by
  let C:=incomingParameterSlice σ
  let D:=fun y=>fderiv ℝ prior y (C w)
  have A : AnalyticAt ℝ D (C x) := ((ContinuousLinearMap.apply ℝ MovingInput (C w)).analyticAt _).comp H.fderiv
  have T : ∀ᶠ q in 𝓝 x,AnalyticAt ℝ prior (C q) := C.continuous.continuousAt.tendsto.eventually H.eventually_analyticAt
  have E : (fun y=>fderiv ℝ (actualIncomingPosition σ prior) y w)=ᶠ[𝓝 x]D∘C :=
    T.mono fun y h=>actual_incoming_first_spatial_partial σ prior y w h
  rw [E.fderiv_eq (𝕜:=ℝ)]
  exact congrArg (fun M : JointTransverse→L[ℝ]MovingInput=>M v)
    (A.differentiableAt.hasFDerivAt.comp x C.hasFDerivAt).fderiv

theorem actual_incoming_registered_return
    (σ : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput)
    (x : JointTransverse) (q : JointLift)
    (S : q=incomingParameterSlice σ x)
    (H : prior (ParameterCircle.deck q)=registeredDeck (prior q)) :
    prior (ParameterCircle.deck (incomingParameterSlice σ x))=registeredDeck (actualIncomingPosition σ prior x) := by
  subst q;exact H

#print axioms actual_incoming_joint_position_is_analytic
#print axioms actual_incoming_slice_is_exact_native_trace
#print axioms actual_incoming_first_spatial_partial
#print axioms actual_incoming_second_spatial_partial
#print axioms actual_incoming_registered_return
end
end SAQG.Sections.Gravity.MaterialExterior
