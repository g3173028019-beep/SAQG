import CK.StageMarkCarry
import CK.ActualEarlyGramReadback
/-! Read both mark equations from the actual native z,x,t solved
systems, with the literal lower angular jets and physical connections. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder
open Filter Set Matrix
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

theorem original_actual_z_CK_transports_two_mark_rows
    (p : ChartParameters) (r : TX P→LowerCKJet) (g : TX P→SpatialStageForcing)
    (N : TX P→Tangent) (c : TX P→Fin 8→ℝ)
    (X : TX P→MovingInput) (q : TX P) (y : P)
    (Ndet : (analyticCKMatrix p (packZCauchyKnown (r q) (earlyZActualLower y X q)) (N q)).det≠0)
    (D : CKSecondOrderAt (fun _ : Unit=>y) (originalZStageFirstRhs p r g N c) X q) :
    let a:=actualCoordinateCovariantAccel p X eₜ q
    actualHistoryMarkP p X eₜ (stageSpatialDir y) q a=(g q).pRow ∧
    actualHistoryMarkQ p X eₜ (stageSpatialDir y) q a= -(g q).pRowY-actualHistoryMarkL p X eₜ (stageSpatialDir y) q := by
  intro a
  let j:=packZCauchyKnown (r q) (earlyZActualLower y X q)
  let v:=zStageCovariantCoordinates p j (g q) (N q) (c q)
  have E : readPartial (readPartial X eₜ) eₜ q=spatialStageOrdinaryAcceleration p j 0 v := D
  have A : a=offsetDirection v := by
    change readPartial (readPartial X eₜ) eₜ q+decodedConnectionCorrection p j.point (j.spatialRate 0)=offsetDirection v
    rw [E,spatialStageOrdinaryAcceleration,sub_add_cancel]
  rw [A]
  exact ⟨original_z_early_stage_prescribed_acceleration_rows p j (g q) (N q) (c q) Ndet 3,
    original_z_early_stage_prescribed_acceleration_rows p j (g q) (N q) (c q) Ndet 4⟩

theorem original_actual_x_CK_transports_two_mark_rows
    (p : ChartParameters) (r : TX P→LowerCKJet) (g : TX P→SpatialStageForcing)
    (N : TX P→Tangent) (c : TX P→Fin 5→ℝ)
    (X : TX P→MovingInput) (q : TX P) (z y : P)
    (Ndet : (analyticCKMatrix p (packXCauchyKnown (r q) (earlyXActualLower z y X q)) (N q)).det≠0)
    (D : CKSecondOrderAt ![z,y] (originalXStageFirstRhs p r g N c) X q) :
    let a:=actualCoordinateCovariantAccel p X eₜ q
    actualHistoryMarkP p X eₜ (stageSpatialDir y) q a=(g q).pRow ∧
    actualHistoryMarkQ p X eₜ (stageSpatialDir y) q a= -(g q).pRowY-actualHistoryMarkL p X eₜ (stageSpatialDir y) q := by
  intro a
  let j:=packXCauchyKnown (r q) (earlyXActualLower z y X q)
  let v:=xStageCovariantCoordinates p j (g q) (N q) (c q)
  have E : readPartial (readPartial X eₜ) eₜ q=spatialStageOrdinaryAcceleration p j 1 v := D
  have A : a=offsetDirection v := by
    change readPartial (readPartial X eₜ) eₜ q+decodedConnectionCorrection p j.point (j.spatialRate 1)=offsetDirection v
    rw [E,spatialStageOrdinaryAcceleration,sub_add_cancel]
  rw [A]
  exact ⟨original_x_early_stage_prescribed_acceleration_rows p j (g q) (N q) (c q) Ndet 6,
    original_x_early_stage_prescribed_acceleration_rows p j (g q) (N q) (c q) Ndet 7⟩

theorem original_actual_temporal_CK_transports_two_mark_rows
    (p : ChartParameters) (g : TX P→CKForcing) (N : TX P→Tangent)
    (X : TX P→MovingInput) (q : TX P) (u : Fin 3→P)
    (Ndet : (analyticCKMatrix p (actualTemporalLowerJet u X q) (N q)).det≠0)
    (D : CKSecondOrderAt u (actualTemporalCkRhs p g N) X q) :
    let a:=actualCoordinateCovariantAccel p X eₜ q
    actualHistoryMarkP p X eₜ (stageSpatialDir (u 2)) q a=(g q).registerP ∧
    actualHistoryMarkQ p X eₜ (stageSpatialDir (u 2)) q a=
      -(g q).registerPY-actualHistoryMarkL p X eₜ (stageSpatialDir (u 2)) q := by
  intro a
  let j:=actualTemporalLowerJet u X q
  let v:=solvedCovariantCK p j (g q) (N q)
  have E : readPartial (readPartial X eₜ) eₜ q=solvedOrdinaryCK p j (g q) (N q) := D
  have A : a=offsetDirection v := by
    change readPartial (readPartial X eₜ) eₜ q+decodedConnectionCorrection p j.point j.sRate=offsetDirection v
    rw [E,solvedOrdinaryCK,sub_add_cancel]
  rw [A]
  have Q:=solved_CK_rows_exact p j (g q) (N q) Ndet
  change analyticCKMatrix p j (N q) *ᵥ v=analyticCKRHS p j (g q) at Q
  rw [←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec] at Q
  have Y (i : Fin 3) := congrFun Q (Fin.natAdd 10 i)
  have R0:=Y 0
  have R1:=Y 1
  rw [actual_CK_map_entries,Fin.addCases_right,analyticCKRHS,Fin.addCases_right] at R0 R1
  exact ⟨R0,R1⟩

#print axioms original_actual_z_CK_transports_two_mark_rows
#print axioms original_actual_x_CK_transports_two_mark_rows
#print axioms original_actual_temporal_CK_transports_two_mark_rows
end
end SAQG.Sections.Gravity.MaterialExterior
