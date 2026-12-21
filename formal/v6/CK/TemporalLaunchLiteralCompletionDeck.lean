import CK.TemporalLaunchLiteralCompletion
/-! The physically chosen E3 completion of the quiet launch commutes
with the actual angular turn on the admissible native chart. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialRankClosure
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1050000
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark analyticCKMatrix actualCKMap

private theorem referenceQuietTemporalLower_returns (z : JointTransverse) :
    quietTemporalReferenceLower (nextCauchyAngularDeck z)=registeredCKLowerJet (quietTemporalReferenceLower z) := by
  have Z : registeredDeckOffsets (0:FieldOffsets)=0:=map_zero originalRegisteredOffsetTwist
  have V (a : Spacetime) : registeredDeckRate (a,0)=(a,0) := by
    exact Prod.ext rfl Z
  have N (i : Fin 3) : registeredDeckRate
      (![nativeQuietDirection 0 1 0 0,nativeQuietDirection 0 0 1 0,nativeQuietDirection 0 0 0 1] i)=
       ![nativeQuietDirection 0 1 0 0,nativeQuietDirection 0 0 1 0,nativeQuietDirection 0 0 0 1] i := by
    fin_cases i <;> exact V _
  have Q : registeredDeck (quietTemporalReferenceSpacetime z,0)=
      (quietTemporalReferenceSpacetime (nextCauchyAngularDeck z),0) := by
    exact Prod.ext rfl Z
  unfold quietTemporalReferenceLower registeredCKLowerJet quietFullCompletionJet
  rw [Q]
  have S : registeredDeckRate (nativeQuietDirection 1 0 0 0)=nativeQuietDirection 1 0 0 0:=V _
  have O : registeredDeckRate (0:MovingInput)=0:=V _
  simp only [S,N,O]

private theorem quiet_time_anchor_twist (p : ChartParameters) :
    originalRegisteredOffsetTwist (timeOffsetAnchor p)=timeOffsetAnchor p := by
  funext i; fin_cases i <;> simp [originalRegisteredOffsetTwist,registeredDeckOffsets,timeOffsetAnchor]

private theorem quiet_control_reading_ret (ref : Reference) (i : Fin 3) (y : ℝ) :
    quietTemporalReferenceControlLastReading ref i (y+2*Real.pi)=
      quietTemporalReferenceControlLastReading ref i y := by
  unfold quietTemporalReferenceControlLastReading
  rw [original_quiet_source_three_seeds_literal_deck,original_quiet_source_three_seeds_literal_deck,
    original_material_deck_pair_invariant]

theorem original_quiet_temporal_reference_controls_return
    (ref : Reference) (z : JointTransverse) (i : Fin 3)
    (H : DeckLowerAdmissibility (physicalQuietParams ref ref.η) (quietTemporalReferenceLower z))
    (D : (analyticCKMatrix (physicalQuietParams ref ref.η)
      (quietTemporalReferenceLower z) (originalQuietTemporalCompletionField ref z)).det≠0)
    (D' : (analyticCKMatrix (physicalQuietParams ref ref.η)
      (quietTemporalReferenceLower (nextCauchyAngularDeck z))
      (originalQuietTemporalCompletionField ref (nextCauchyAngularDeck z))).det≠0) :
    quietTemporalReferenceControls ref (nextCauchyAngularDeck z) i=
      originalRegisteredOffsetTwist (quietTemporalReferenceControls ref z i) := by
  let p:=physicalQuietParams ref ref.η
  let j:=quietTemporalReferenceLower z
  let jd:=quietTemporalReferenceLower (nextCauchyAngularDeck z)
  let N:=originalQuietTemporalCompletionField ref z
  let Nd:=originalQuietTemporalCompletionField ref (nextCauchyAngularDeck z)
  let C:=quietTemporalReferenceControlLastReading ref i z.1.2.2
  have J : jd=registeredCKLowerJet j:=referenceQuietTemporalLower_returns z
  have K : Nd=physicalDeckTangent N:=original_quiet_source_three_seeds_literal_deck ref 2 z.1.2.2
  have U : Function.Injective (actualCKMap p jd Nd) := by
    intro u v e
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      ((analyticCKMatrix p jd Nd).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr D'))
    rw [←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,e]
  apply U
  change actualCKMap p jd Nd (actualContinuedQuietTemporalControl p jd Nd i
      (quietTemporalReferenceControlLastReading ref i (z.1.2.2+2*Real.pi)))=
    actualCKMap p jd Nd (originalRegisteredOffsetTwist (actualContinuedQuietTemporalControl p j N i C))
  rw [original_actual_continued_quiet_normal_columns_read p jd Nd i _ D',quiet_control_reading_ret,J,K,
    original_actual_CK_measured_matrix_deck p j N _ H,original_actual_continued_quiet_normal_columns_read p j N i C D]

theorem original_literal_quiet_temporal_completion_returns_on_registered_chart
    (ref : Reference) (n : ℕ) (α β : ℝ) (z : JointTransverse)
    (H : DeckLowerAdmissibility (physicalQuietParams ref ref.η) (quietTemporalReferenceLower z))
    (D : (analyticCKMatrix (physicalQuietParams ref ref.η)
      (quietTemporalReferenceLower z) (originalQuietTemporalCompletionField ref z)).det≠0)
    (D' : (analyticCKMatrix (physicalQuietParams ref ref.η)
      (quietTemporalReferenceLower (nextCauchyAngularDeck z))
      (originalQuietTemporalCompletionField ref (nextCauchyAngularDeck z))).det≠0) :
    originalQuietTemporalLaunchCompletion ref n α β (nextCauchyAngularDeck z)=
      originalQuietTemporalLaunchCompletion ref n α β z := by
  let z':=nextCauchyAngularDeck z
  let p:=physicalQuietParams ref ref.η
  let j:=quietTemporalReferenceLower z
  let jd:=quietTemporalReferenceLower z'
  let Y:=quietHarmonicOffsetY n α β z.1.1 z.1.2.1 z.1.2.2 (quietTemporalReferenceControls ref z)
  let Yd:=quietHarmonicOffsetY n α β z'.1.1 z'.1.2.1 z'.1.2.2 (quietTemporalReferenceControls ref z')
  have BC : sourceTLaunch n 1 α z'.1.1 z'.1.2.2=sourceTLaunch n 1 α z.1.1 z.1.2.2 :=
    (original_source_launch_and_drive_are_periodic n 0 1 α z.1.1 0 0 0).2.1 z.1.2.2
  have S : Real.sin ((n:ℝ)*z'.1.2.2)=Real.sin ((n:ℝ)*z.1.2.2) := by
    change Real.sin ((n:ℝ)*(z.1.2.2+2*Real.pi))=_
    rw [mul_add,Real.sin_add_nat_mul_two_pi]
  have E : Yd=originalRegisteredOffsetTwist Y := by
    unfold Yd Y quietHarmonicOffsetY
    rw [map_add,map_add,map_smul,map_smul,map_smul,BC,S]
    rw [original_quiet_temporal_reference_controls_return ref z 0 H D D',
      original_quiet_temporal_reference_controls_return ref z 1 H D D',
      original_quiet_temporal_reference_controls_return ref z 2 H D D']
    rfl
  have J : jd=registeredCKLowerJet j:=referenceQuietTemporalLower_returns z
  have K : originalQuietTemporalCompletionField ref z'=physicalDeckTangent (originalQuietTemporalCompletionField ref z):=
    original_quiet_source_three_seeds_literal_deck ref 2 z.1.2.2
  have W : offsetTangentLinear p jd.point Yd=physicalDeckTangent (offsetTangentLinear p j.point Y) := by
    rw [E,J]
    change actualChartVelocity p (registeredDeck j.point) (registeredDeckRate (offsetDirection Y))=
       physicalDeckTangent (actualChartVelocity p j.point (offsetDirection Y))
    exact original_material_chart_velocity_deck p j.point (offsetDirection Y) H.fields H.fieldsDeck
  have v : literalQuietTemporalTrialOffsets ref n α β z'=
      originalRegisteredOffsetTwist (literalQuietTemporalTrialOffsets ref n α β z) := by
    change quietNormalizedLaunchOffset p jd.point z.2.2.1 Yd=
      originalRegisteredOffsetTwist (quietNormalizedLaunchOffset p j.point z.2.2.1 Y)
    unfold quietNormalizedLaunchOffset
    rw [W,original_material_deck_pair_invariant,map_add,map_smul,map_smul,quiet_time_anchor_twist,E]
  unfold originalQuietTemporalLaunchCompletion
  change actualCKMap p jd (originalQuietTemporalCompletionField ref z') (literalQuietTemporalTrialOffsets ref n α β z') 12=
     actualCKMap p j (originalQuietTemporalCompletionField ref z) (literalQuietTemporalTrialOffsets ref n α β z) 12
  rw [J,K,v,original_actual_CK_measured_matrix_deck p j _ _ H]

#print axioms original_quiet_temporal_reference_controls_return
#print axioms original_literal_quiet_temporal_completion_returns_on_registered_chart
end
end SAQG.Sections.Gravity.MaterialExterior
