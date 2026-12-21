import CK.TemporalLaunchResolvedOnOpen
import CK.TemporalLaunchReferenceGate
/-! All mandatory physical launch rows are read on the actual native
velocity after the affine laboratory-coordinate anchor is restored.
This is the literal 1+3+6+2 row readout, not a modeled launch. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1000000
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark

theorem original_temporal_native_launch_reads_every_propagated_initial_row
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (v : FieldOffsets)
    (n : ℕ) (ε α x y c : ℝ)
    (F : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point)
    (D : (offsetDecodedMatrix p j.point).det≠0)
    (M : AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2))
    (Fit : literalTemporalLaunchRows p j N v=originalTemporalLaunchTarget n ε α x y c) :
    let u:=nativeOrdinaryLaunchVelocity p j.point timeSpacetimeRate v
    let W:=actualChartVelocity p j.point u
    u.1=timeSpacetimeRate ∧ targetPair p.κ W W= -1 ∧
      (∀ i,targetPair p.κ W (actualChartVelocity p j.point (j.spatialRate i))=0) ∧
      (∀ k : Fin 6,2*targetPair p.κ W (actualLowerSpatial p j (threeSpatialPairs k).1 (threeSpatialPairs k).2)=0) ∧
      covectorP (movingActualMark p) (j.point,j.spatialRate 2) u=sourceTLaunch n ε α x y ∧
      localJetQ (movingActualMark p) j.angular u= -deriv (sourceTLaunch n ε α x) y ∧
      targetPair p.κ W N=c := by
  intro u W
  obtain ⟨U,V⟩:=actual_native_ordinary_launch_realizes_physical_target p j.point timeSpacetimeRate v F.compact D
  obtain ⟨P,Q⟩:=original_temporal_native_Cauchy_splice_preserves_both_mark_rows p j.angular v M F D
  have K (i : Fin 13) (hi : i≠0) : actualCKMap p j N v i=originalTemporalLaunchTarget n ε α x y c i := by
    have T:=congrFun Fit i
    unfold literalTemporalLaunchRows at T
    rwa [Function.update_of_ne hi] at T
  have V0 : targetPair p.κ W W= -1 := by
    have T := congrFun Fit 0
    rw [original_temporal_launch_is_literal_trial_velocity_rows,←actual_CK_matrix_represents_readout,
      LinearMap.toMatrix'_mulVec,launchCKMap_first_row] at T
    change actualChartVelocity p j.point u=actualChartVelocity p j.point (offsetDirection v) at V
    rw [show W=actualChartVelocity p j.point u from rfl,V]
    exact T
  refine ⟨U,V0,?_,?_,?_,?_,?_⟩
  · intro i
    have T:=K (Fin.castAdd 3 (Fin.castAdd 6 i.succ)) (by
      intro h
      have h0:=congrArg Fin.val h
      simp at h0)
    rw [actual_CK_map_entries,Fin.addCases_left,lowerGramLeft,Fin.addCases_left,Fin.cases_succ] at T
    rw [show W=actualChartVelocity p j.point u from rfl,V]
    fin_cases i <;> exact T
  · intro i
    have T:=K (Fin.castAdd 3 (Fin.natAdd 4 i)) (by
      intro h
      have h0:=congrArg Fin.val h
      simp at h0)
    rw [actual_CK_map_entries,Fin.addCases_left,lowerGramLeft,Fin.addCases_right] at T
    have r0 : originalTemporalLaunchTarget n ε α x y c (Fin.castAdd 3 (Fin.natAdd 4 i))=0 := by
      fin_cases i <;> rfl
    rw [r0] at T
    rw [show W=actualChartVelocity p j.point u from rfl,V]
    exact T
  · exact P.trans (K 10 (by decide))
  · exact Q.trans (K 11 (by decide))
  · rw [show W=actualChartVelocity p j.point u from rfl,V]
    exact K 12 (by decide)

#print axioms original_temporal_native_launch_reads_every_propagated_initial_row
end
end SAQG.Sections.Gravity.MaterialExterior
