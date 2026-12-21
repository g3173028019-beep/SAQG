import CK.TemporalLaunchPhysicalReadback
/-! The actual temporal Cauchy matrix at the anchored incoming
velocity is precisely the same measured matrix as the launch
Jacobian before doubling the time-length row. Neither the temporal
mixed jets nor the affine chart anchor add another rank hypothesis. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 950000
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark targetPair actualChartVelocity actualChartLowerSecond analyticCKMatrix

theorem original_temporal_principal_matrix_ignores_mixed_jets
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (m : Fin 3→MovingInput) :
    analyticCKMatrix p {j with mixedSecond:=m} N=analyticCKMatrix p j N := by
  unfold analyticCKMatrix
  rfl

theorem original_anchored_temporal_Cauchy_matrix_is_literal_measured_launch_matrix
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (v : FieldOffsets) (m : Fin 3→MovingInput)
    (F : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point)
    (D : (offsetDecodedMatrix p j.point).det≠0) :
    let u:=nativeOrdinaryLaunchVelocity p j.point timeSpacetimeRate v
    analyticCKMatrix p {j with sRate:=u,mixedSecond:=m} N =
      analyticCKMatrix p (launchRowsAtVelocity p j v) N := by
  intro u
  rw [original_temporal_principal_matrix_ignores_mixed_jets p {j with sRate:=u} N m]
  let k := {j with sRate:=u}
  let l := launchRowsAtVelocity p j v
  have V : actualChartVelocity p k.point k.sRate=actualChartVelocity p l.point l.sRate :=
    (actual_native_ordinary_launch_realizes_physical_target p j.point timeSpacetimeRate v F.compact D).2
  change analyticCKMatrix p k N=analyticCKMatrix p l N
  rw [←actual_CK_matrix_represents_readout,←actual_CK_matrix_represents_readout]
  congr 1
  apply LinearMap.ext
  intro w
  funext i
  have Q : localJetQ (movingActualMark p) k.angular=localJetQ (movingActualMark p) l.angular:=rfl
  have J (a b : Fin 3) : actualLowerSpatial p k a b=actualLowerSpatial p l a b := rfl
  rw [actual_CK_map_entries,actual_CK_map_entries]
  induction i using Fin.addCases (m:=10) (n:=3) with
  | left i =>
    simp only [Fin.addCases_left,lowerGramLeft]
    induction i using Fin.addCases (m:=4) (n:=6) with
    | left i =>
      cases i using Fin.cases with
      | zero => rw [Fin.addCases_left,Fin.addCases_left,Fin.cases_zero,Fin.cases_zero,V]; rfl
      | succ i => rfl
    | right i =>
      rw [Fin.addCases_right,Fin.addCases_right,J]; rfl
  | right i =>
    rw [Fin.addCases_right,Fin.addCases_right,Q]
    rfl

theorem original_native_temporal_Cauchy_rank_from_actual_launch_jacobian
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (v : FieldOffsets) (m : Fin 3→MovingInput)
    (F : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point)
    (D : (offsetDecodedMatrix p j.point).det≠0)
    (R : (literalTemporalLaunchDiffMat p j N v).det≠0) :
    let u:=nativeOrdinaryLaunchVelocity p j.point timeSpacetimeRate v
    (analyticCKMatrix p {j with sRate:=u,mixedSecond:=m} N).det≠0 := by
  intro u
  rw [original_anchored_temporal_Cauchy_matrix_is_literal_measured_launch_matrix p j N v m F D]
  intro h
  apply R
  unfold literalTemporalLaunchDiffMat
  rw [Matrix.det_mul,h,mul_zero]

#print axioms original_temporal_principal_matrix_ignores_mixed_jets
#print axioms original_anchored_temporal_Cauchy_matrix_is_literal_measured_launch_matrix
#print axioms original_native_temporal_Cauchy_rank_from_actual_launch_jacobian
end
end SAQG.Sections.Gravity.MaterialExterior
