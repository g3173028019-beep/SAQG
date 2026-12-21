import CK.TemporalLaunchPrincipalRankTransfer
/-! Actual principal rank is an open condition on the selected branch
itself. No independently chosen array of nonsingular t matrices is
introduced between the velocity fit and its analytic Cauchy solve. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 700000
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark analyticCKMatrix

theorem original_actual_selected_temporal_launch_rank_is_open
    (p : ChartParameters) (prior : JointLift→MovingInput)
    (N : JointTransverse→Tangent) (V : JointTransverse→FieldOffsets) (x : JointTransverse)
    (P : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder x))
    (N0 : AnalyticTangent N x) (V0 : AnalyticAt ℝ V x)
    (F : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (actualIncomingPosition tOriginalOrder prior x))
    (M : let j:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs x
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2))
    (R : (analyticCKMatrix p (launchRowsAtVelocity p
      (actualIncomingTemporalLaunchJet prior measuredTemporalDirs x) (V x)) (N x)).det≠0) :
    ∀ᶠ q in 𝓝 x,(analyticCKMatrix p (launchRowsAtVelocity p
      (actualIncomingTemporalLaunchJet prior measuredTemporalDirs q) (V q)) (N q)).det≠0 := by
  let j:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs
  let k:=fun z=>launchRowsAtVelocity p (j z) (V z)
  have A := actual_transferred_temporal_launch_jet_analytic prior measuredTemporalDirs x P
  have B : AnalyticAt ℝ (fun z=>offsetDirection (V z)) x :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : JointTransverse=>(0:Spacetime)) x).prod V0
  have K : AnalyticCKJetAt k x:=⟨A.point,B,A.space,A.space2,A.mixed⟩
  exact (original_CK_actual_common_rows_joint_analytic p K N0 F M).det.continuousAt.eventually_ne R

theorem original_actual_native_temporal_rank_persists_through_launch
    (p : ChartParameters) (prior : JointLift→MovingInput)
    (N : JointTransverse→Tangent) (V : JointTransverse→FieldOffsets) (x : JointTransverse)
    (P : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder x))
    (N0 : AnalyticTangent N x) (V0 : AnalyticAt ℝ V x)
    (F : ∀ᶠ q in 𝓝 x,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (actualIncomingPosition tOriginalOrder prior q))
    (M : let j:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs x
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2))
    (D : ∀ᶠ q in 𝓝 x,(offsetDecodedMatrix p (actualIncomingPosition tOriginalOrder prior q)).det≠0)
    (R : (analyticCKMatrix p (launchRowsAtVelocity p
      (actualIncomingTemporalLaunchJet prior measuredTemporalDirs x) (V x)) (N x)).det≠0) :
    ∀ᶠ q in 𝓝 x,∀ m : Fin 3→MovingInput,
      let j:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs q
      let u:=nativeOrdinaryLaunchVelocity p j.point timeSpacetimeRate (V q)
      (analyticCKMatrix p {j with sRate:=u,mixedSecond:=m} (N q)).det≠0 := by
  filter_upwards [original_actual_selected_temporal_launch_rank_is_open p prior N V x P N0 V0 F.self_of_nhds M R,F,D] with q h f d
  intro m
  dsimp only
  rw [original_anchored_temporal_Cauchy_matrix_is_literal_measured_launch_matrix p
    (actualIncomingTemporalLaunchJet prior measuredTemporalDirs q) (N q) (V q) m f d]
  exact h

#print axioms original_actual_selected_temporal_launch_rank_is_open
#print axioms original_actual_native_temporal_rank_persists_through_launch
end
end SAQG.Sections.Gravity.MaterialExterior
