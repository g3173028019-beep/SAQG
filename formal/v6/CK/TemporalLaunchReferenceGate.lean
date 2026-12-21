import CK.QuietTemporalFullGermFit
import CK.ActualTemporalLaunchSameSpatialBranch
/-! The single exact t-launch seed and its rank on the previously
constructed x-history. All finite fit/rank rows are discharged by
the original source-range quiet data, not by a new nonsingularity
assumption on the solved velocity. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietMaterialReference SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

theorem original_actual_transferred_t_launch_seed_fits_and_is_regular
    (ref : Reference) (S0 : SourceRange ref) (prior : JointLift→MovingInput)
    (P : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder (quietTemporalCenter ref.y)))
    (Q : nativeFrozenStage xOriginalOrder prior 0=ᶠ[𝓝 ((0:ℝ),angularCenter xOriginalOrder ref.y)]quietXProfile)
    (n : ℕ) (hn : n≠0) (α : ℝ) :
    let p:=physicalQuietParams ref ref.η
    let N:=actualQuietCompletion ref ref.η
    let j:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs (quietTemporalCenter ref.y)
    let v:=timeOffsetAnchor p
    literalTemporalLaunchRows p j N v=
      originalTemporalLaunchTarget n 0 α 0 ref.y (actualCKMap p j N v 12) ∧
    (analyticCKMatrix p (launchRowsAtVelocity p j v) N).det≠0 ∧
    (literalTemporalLaunchDiffMat p j N v).det≠0 := by
  intro p N j v
  obtain ⟨R,hR,hTube⟩:=meridian_tube_exists ref.S0 ref.d S0.radius
  have HX : cx (materialRingPoint ref.y,0)∈Ioo (-R) R := ⟨neg_lt_zero.mpr hR,hR⟩
  have A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (actualQuietCKJet ref.y).point :=
    actual_moving_full_target_analytic p
      (moving_actual_field_analytic p R hR S0.dpos.ne' hTube _ HX)
  have J : j={actualQuietCKJet ref.y with sRate:=0}:=
    original_quiet_x_history_supplies_temporal_rank_jets prior ref.y P Q
  have NR : (analyticCKMatrix p (launchRowsAtVelocity p j v) N).det≠0 := by
    rw [J,original_actual_quiet_temporal_launch_matrix_is_same_rank_matrix p ref.y N A]
    exact literal_quiet_reference_CK_nonsingular ref S0
  have C := (original_quiet_transferred_x_actual_Vepsilon_fits_all_temporal_launch_rows ref S0 prior P Q n hn α 0).self_of_nhds
  have N0 (z : MovingInput) (u : FieldOffsets) : quietNormalizedLaunchOffset p z 0 u=v := by
    simp [quietNormalizedLaunchOffset,v]
  let Y:=quietHarmonicOffsetY n α 0 0 0 ref.y (quietTemporalLaunchColumns ref)
  change literalTemporalLaunchRows p j N (quietNormalizedLaunchOffset p j.point 0 Y)=
    originalTemporalLaunchTarget n 0 α 0 ref.y
      (actualCKMap p j N (quietNormalizedLaunchOffset p j.point 0 Y) 12) at C
  rw [N0] at C
  exact ⟨C,NR,original_temporal_launch_exact_rank p j N v NR⟩

#print axioms original_actual_transferred_t_launch_seed_fits_and_is_regular
end
end SAQG.Sections.Gravity.MaterialExterior
