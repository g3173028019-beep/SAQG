import CK.ActualTemporalLaunchUniformFit
import Gravity.MaterialCKMeasuredMatrixDeck
import Mathlib.Analysis.Calculus.FDeriv.Add
/-! The velocity-selector patch seam is implied by the actual previous
position return and the exact measured target/mark matrix covariance.
The angle turn differentiates with identity on the input and the
actual registered offset twist on the physical chart output. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark actualCKMap analyticCKMatrix

private def incomingAngleShift : JointTransverse := ((0,0,2*Real.pi),0)

private theorem next_launch_angle_is_translation (q : JointTransverse) :
    nextCauchyAngularDeck q=q+incomingAngleShift := by
  rcases q with ⟨⟨x,z,y⟩,k⟩
  simp [nextCauchyAngularDeck,incomingAngleShift,Prod.add_def]

private def launchDeckLinear : MovingInput→L[ℝ]MovingInput :=
  (ContinuousLinearMap.inl ℝ Spacetime FieldOffsets).comp (ContinuousLinearMap.fst ℝ Spacetime FieldOffsets)+
  (ContinuousLinearMap.inr ℝ Spacetime FieldOffsets).comp
    (originalRegisteredOffsetTwist.comp (ContinuousLinearMap.snd ℝ Spacetime FieldOffsets))

private theorem launchDeckLinear_rate (w : MovingInput) : launchDeckLinear w=registeredDeckRate w := by
  apply Prod.ext
  · exact add_zero _
  · exact zero_add _

private theorem launchDeckAffine (w : MovingInput) :
    registeredDeck w=launchDeckLinear w+((0,0,0,2*Real.pi),0) := by
  rw [launchDeckLinear_rate]
  rcases w with ⟨⟨t,x,z,y⟩,k⟩
  simp [registeredDeck,registeredDeckRate,ct,cx,cz,cy,Prod.add_def]

private theorem launch_deck_first_jet (X : JointTransverse→MovingInput) (q d : JointTransverse)
    (A : DifferentiableAt ℝ X q)
    (R : (fun w=>X (nextCauchyAngularDeck w))=ᶠ[𝓝 q]fun w=>registeredDeck (X w)) :
    fderiv ℝ X (nextCauchyAngularDeck q) d=registeredDeckRate (fderiv ℝ X q d) := by
  have AR : HasFDerivAt (fun w=>registeredDeck (X w)) (launchDeckLinear.comp (fderiv ℝ X q)) q := by
    have L := (launchDeckLinear.hasFDerivAt.comp q A.hasFDerivAt).add_const (((0,0,0,2*Real.pi),0):MovingInput)
    exact L.congr_of_eventuallyEq (.of_forall fun w=>launchDeckAffine (X w))
  have D := congrArg (fun L : JointTransverse→L[ℝ]MovingInput=>L d) ((R.fderiv_eq (𝕜:=ℝ)).trans AR.fderiv)
  have E : (fun w=>X (nextCauchyAngularDeck w))=(fun w=>X (w+incomingAngleShift)) :=
    funext fun w=>congrArg X (next_launch_angle_is_translation w)
  rw [E,fderiv_comp_add_right,←next_launch_angle_is_translation] at D
  exact D.trans (launchDeckLinear_rate _)

theorem original_actual_incoming_temporal_launch_jet_returns
    (prior : JointLift→MovingInput) (d : Fin 3→JointTransverse) (q : JointTransverse)
    (A : AnalyticAt ℝ (actualIncomingPosition tOriginalOrder prior) q)
    (R : (fun w=>actualIncomingPosition tOriginalOrder prior (nextCauchyAngularDeck w))=ᶠ[𝓝 q]
      fun w=>registeredDeck (actualIncomingPosition tOriginalOrder prior w)) :
    actualIncomingTemporalLaunchJet prior d (nextCauchyAngularDeck q)=
      registeredCKLowerJet (actualIncomingTemporalLaunchJet prior d q) := by
  let X:=actualIncomingPosition tOriginalOrder prior
  have U (i : Fin 3) : fderiv ℝ X (nextCauchyAngularDeck q) (d i)=
      registeredDeckRate (fderiv ℝ X q (d i)) := launch_deck_first_jet X q (d i) A.differentiableAt R
  have W (i : Fin 3) : (fun w=>fderiv ℝ X (nextCauchyAngularDeck w) (d i))=ᶠ[𝓝 q]
      fun w=>registeredDeckRate (fderiv ℝ X w (d i)) := by
    filter_upwards [A.eventually_analyticAt,eventually_eventually_nhds.mpr R] with w aw rw'
    exact launch_deck_first_jet X w (d i) aw.differentiableAt rw'
  have V (i j : Fin 3) : fderiv ℝ (fun w=>fderiv ℝ X w (d j)) (nextCauchyAngularDeck q) (d i)=
      registeredDeckRate (fderiv ℝ (fun w=>fderiv ℝ X w (d j)) q (d i)) := by
    let f:=fun w=>fderiv ℝ X w (d j)
    have a : AnalyticAt ℝ f q:=((ContinuousLinearMap.apply ℝ MovingInput (d j)).analyticAt _).comp A.fderiv
    have L : HasFDerivAt (fun w=>registeredDeckRate (f w)) (launchDeckLinear.comp (fderiv ℝ f q)) q :=
      (launchDeckLinear.hasFDerivAt.comp q a.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (.of_forall fun w=>(launchDeckLinear_rate (f w)).symm)
    have E : (fun w=>f (nextCauchyAngularDeck w))=(fun w=>f (w+incomingAngleShift)) :=
      funext fun w=>congrArg f (next_launch_angle_is_translation w)
    have K := congrArg (fun L : JointTransverse→L[ℝ]MovingInput=>L (d i)) (((W j).fderiv_eq (𝕜:=ℝ)).trans L.fderiv)
    change (fderiv ℝ (fun w=>f (nextCauchyAngularDeck w)) q) (d i)=_ at K
    rw [E,fderiv_comp_add_right,←next_launch_angle_is_translation] at K
    exact K.trans (launchDeckLinear_rate _)
  have P0 : X (nextCauchyAngularDeck q)=registeredDeck (X q):=R.eq_of_nhds
  have Z : registeredDeckRate 0=0 := (launchDeckLinear_rate _).symm.trans (map_zero _)
  change LowerCKJet.mk (X (nextCauchyAngularDeck q)) 0
    (fun i=>fderiv ℝ X (nextCauchyAngularDeck q) (d i))
    (fun i j=>fderiv ℝ (fun w=>fderiv ℝ X w (d j)) (nextCauchyAngularDeck q) (d i)) (fun _=>0) = _
  rw [P0,funext U,funext fun i=>funext (V i)]
  unfold actualIncomingTemporalLaunchJet registeredCKLowerJet
  change LowerCKJet.mk _ 0 _ _ (fun _=>0)=LowerCKJet.mk _ (registeredDeckRate 0) _ _ (fun _=>registeredDeckRate 0)
  rw [Z]

theorem original_actual_transferred_temporal_launch_rows_respect_seam
    (p : ChartParameters) (prior : JointLift→MovingInput) (d : Fin 3→JointTransverse)
    (N : JointTransverse→Tangent) (q : JointTransverse) (w : FieldOffsets)
    (A : AnalyticAt ℝ (actualIncomingPosition tOriginalOrder prior) q)
    (R : (fun z=>actualIncomingPosition tOriginalOrder prior (nextCauchyAngularDeck z))=ᶠ[𝓝 q]
      fun z=>registeredDeck (actualIncomingPosition tOriginalOrder prior z))
    (RN : N (nextCauchyAngularDeck q)=physicalDeckTangent (N q))
    (H : DeckLowerAdmissibility p
      (launchRowsAtVelocity p (actualIncomingTemporalLaunchJet prior d q) w)) :
    literalTemporalLaunchRows p (actualIncomingTemporalLaunchJet prior d (nextCauchyAngularDeck q))
      (N (nextCauchyAngularDeck q)) (originalRegisteredOffsetTwist w)=
    literalTemporalLaunchRows p (actualIncomingTemporalLaunchJet prior d q) (N q) w := by
  rw [original_actual_incoming_temporal_launch_jet_returns prior d q A R,RN]
  rw [original_temporal_launch_is_literal_trial_velocity_rows,original_temporal_launch_is_literal_trial_velocity_rows,
    ←actual_CK_matrix_represents_readout,←actual_CK_matrix_represents_readout,
    LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  let j:=actualIncomingTemporalLaunchJet prior d q
  have E : launchRowsAtVelocity p (registeredCKLowerJet j) (originalRegisteredOffsetTwist w)=
      registeredCKLowerJet (launchRowsAtVelocity p j w) := rfl
  change actualCKMap p (launchRowsAtVelocity p (registeredCKLowerJet j) (originalRegisteredOffsetTwist w))
      (physicalDeckTangent (N q)) (originalRegisteredOffsetTwist w)=
    actualCKMap p (launchRowsAtVelocity p j w) (N q) w
  rw [E]
  exact original_actual_CK_measured_matrix_deck p (launchRowsAtVelocity p j w) (N q) w H

#print axioms original_actual_incoming_temporal_launch_jet_returns
#print axioms original_actual_transferred_temporal_launch_rows_respect_seam
end
end SAQG.Sections.Gravity.MaterialExterior
