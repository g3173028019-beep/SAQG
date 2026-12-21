import CK.TransferredQuietTemporalJet
import Gravity.MaterialQuietRankAtSource
/-! The independently measured reference rank is for exactly the
temporal launch on the same x-stage position. At zero preparation the
time-spacetime anchor and the equivalent offset direction give the
same first (time-length) row. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark analyticCKMatrix actualChartVelocity targetPair

theorem original_temporal_time_launch_anchor_physical_rate
    (p : ChartParameters) (q : MovingInput)
    (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) :
    actualChartVelocity p q (offsetDirection (timeOffsetAnchor p))=
      actualChartVelocity p q (nativeQuietDirection 1 0 0 0) := by
  have eq : offsetDirection (timeOffsetAnchor p)+timeLaunchGauge p=nativeQuietDirection 1 0 0 0 := by
    apply Prod.ext
    · exact zero_add _
    · exact add_neg_cancel _
  have S : actualChartVelocity p q (offsetDirection (timeOffsetAnchor p)+timeLaunchGauge p)=
      actualChartVelocity p q (offsetDirection (timeOffsetAnchor p))+actualChartVelocity p q (timeLaunchGauge p) := by
    unfold actualChartVelocity
    exact targetVelocity_add (movingLaboratory p) (movingU p) (movingInv p)
      (offsetDirection (timeOffsetAnchor p)) (timeLaunchGauge p) q
  rw [eq,original_temporal_launch_gauge_has_zero_target_velocity p q A,add_zero] at S
  exact S.symm

theorem original_actual_quiet_temporal_launch_matrix_is_same_rank_matrix
    (p : ChartParameters) (y : ℝ) (N : Tangent)
    (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (actualQuietCKJet y).point) :
    analyticCKMatrix p (launchRowsAtVelocity p {actualQuietCKJet y with sRate:=0} (timeOffsetAnchor p)) N=
      analyticCKMatrix p (actualQuietCKJet y) N := by
  let j:=actualQuietCKJet y
  let v:=timeOffsetAnchor p
  have E : launchRowsAtVelocity p {j with sRate:=0} v=launchRowsAtVelocity p j v := rfl
  change analyticCKMatrix p (launchRowsAtVelocity p {j with sRate:=0} v) N=analyticCKMatrix p j N
  rw [E,←actual_CK_matrix_represents_readout,←actual_CK_matrix_represents_readout]
  congr 1
  apply LinearMap.ext
  intro w
  funext i
  by_cases hi : i=0
  · subst i
    rw [actual_CK_map_entries,actual_CK_map_entries]
    change targetPair p.κ (actualChartVelocity p j.point (offsetDirection w)) (actualChartVelocity p j.point (offsetDirection v))=
      targetPair p.κ (actualChartVelocity p j.point (offsetDirection w)) (actualChartVelocity p j.point (nativeQuietDirection 1 0 0 0))
    rw [original_temporal_time_launch_anchor_physical_rate p j.point A]
  · exact launchCKMap_other_rows p j N v w i hi

theorem original_same_transferred_x_branch_has_exact_temporal_launch_rank
    (p : ChartParameters) (prior : JointLift→MovingInput) (y : ℝ) (N : Tangent)
    (P : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder (quietTemporalCenter y)))
    (Q : nativeFrozenStage xOriginalOrder prior 0=ᶠ[𝓝 ((0:ℝ),angularCenter xOriginalOrder y)]quietXProfile)
    (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (actualQuietCKJet y).point)
    (R : (analyticCKMatrix p (actualQuietCKJet y) N).det≠0) :
    (literalTemporalLaunchDiffMat p (actualIncomingTemporalLaunchJet prior measuredTemporalDirs (quietTemporalCenter y)) N
      (timeOffsetAnchor p)).det≠0 := by
  rw [original_quiet_x_history_supplies_temporal_rank_jets prior y P Q]
  apply original_temporal_launch_exact_rank
  rw [original_actual_quiet_temporal_launch_matrix_is_same_rank_matrix p y N A]
  exact R

theorem original_same_transferred_x_reference_launch_rank
    (ref : SAQG.Quantum.MaterialRankClosure.Reference)
    (S : SAQG.Quantum.MaterialTwelveRows.SourceRange ref)
    (prior : JointLift→MovingInput)
    (P : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder (quietTemporalCenter ref.y)))
    (Q : nativeFrozenStage xOriginalOrder prior 0=ᶠ[𝓝 ((0:ℝ),angularCenter xOriginalOrder ref.y)]quietXProfile)
    (A : let p:=physicalQuietParams ref ref.η
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (actualQuietCKJet ref.y).point) :
    let p:=physicalQuietParams ref ref.η
    (literalTemporalLaunchDiffMat p
      (actualIncomingTemporalLaunchJet prior measuredTemporalDirs (quietTemporalCenter ref.y))
      (actualQuietCompletion ref ref.η) (timeOffsetAnchor p)).det≠0 := by
  intro p
  exact original_same_transferred_x_branch_has_exact_temporal_launch_rank p prior ref.y
    (actualQuietCompletion ref ref.η) P Q A (literal_quiet_reference_CK_nonsingular ref S)

#print axioms original_temporal_time_launch_anchor_physical_rate
#print axioms original_actual_quiet_temporal_launch_matrix_is_same_rank_matrix
#print axioms original_same_transferred_x_branch_has_exact_temporal_launch_rank
#print axioms original_same_transferred_x_reference_launch_rank
end
end SAQG.Sections.Gravity.MaterialExterior
