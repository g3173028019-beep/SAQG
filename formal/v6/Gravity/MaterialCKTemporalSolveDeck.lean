import Gravity.MaterialCKEarlySolveDeck

/-! Original §9 temporal finite solve on the registered seam, including
genuine B_ti and curvature and the actual angular remainder. This
works with source-prescribed coefficients held fixed under the turn
and a completion covector transported as a genuine tangent pairing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.MaterialExterior (originalRegisteredOffsetTwist)
open SAQG.Quantum.CompactReference
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark

private theorem temp_deck_tangent_add (a b : Tangent) :
    physicalDeckTangent (a+b)=physicalDeckTangent a+physicalDeckTangent b := by
  apply Prod.ext
  · rfl
  · change Ws*(a.2+b.2)*Ws=(Ws*a.2*Ws)+(Ws*b.2*Ws)
    rw [Matrix.mul_add,Matrix.add_mul]

theorem original_actual_temporal_mixed_rows_deck (p : ChartParameters) (j : LowerCKJet)
    (h : DeckLowerAdmissibility p j) (hΓ : ActualConnectionDeckNeighborhood p (j.point,j.sRate))
    (i : Fin 3) :
    actualLowerMixed p (registeredCKLowerJet j) i=physicalDeckTangent (actualLowerMixed p j i) := by
  change actualChartVelocity p (registeredDeck j.point) (registeredDeckRate (j.mixedSecond i)) +
      secondForm (movingLaboratory p) (movingU p) (movingInv p)
        (registeredDeckRate j.sRate) (registeredDeckRate (j.spatialRate i)) (registeredDeck j.point)=
      physicalDeckTangent (actualChartVelocity p j.point (j.mixedSecond i)+
        secondForm (movingLaboratory p) (movingU p) (movingInv p) j.sRate (j.spatialRate i) j.point)
  unfold actualChartVelocity
  rw [original_material_chart_velocity_deck p j.point (j.mixedSecond i) h.fields h.fieldsDeck,
    original_material_second_form_deck _ _ _ _ hΓ.around.self_of_nhds.2.2.2.2,temp_deck_tangent_add]

attribute [local irreducible] actualChartVelocity physicalDeckTangent targetPair targetCurvature actualLowerMixed

private def temporalGramForcingEntry (p : ChartParameters) (j : LowerCKJet) (g : CKForcing)
    (k : Fin 6) : ℝ :=
  let i := (threeSpatialPairs k).1
  let l := (threeSpatialPairs k).2
  let V := actualChartVelocity p j.point j.sRate
  g.da i l+g.da l i-g.dss_g i l+2*targetPair p.κ (actualLowerMixed p j i) (actualLowerMixed p j l)+
    2*targetPair p.κ (targetCurvature V (actualChartVelocity p j.point (j.spatialRate i)) V)
      (actualChartVelocity p j.point (j.spatialRate l))

theorem original_actual_temporal_gram_rhs_deck (p : ChartParameters) (j : LowerCKJet) (g : CKForcing)
    (h : DeckLowerAdmissibility p j) (hΓ : ActualConnectionDeckNeighborhood p (j.point,j.sRate)) :
    lowerGramRight p (registeredCKLowerJet j) g=lowerGramRight p j g := by
  have hv (u : MovingInput) :
      actualChartVelocity p (registeredDeck j.point) (registeredDeckRate u)=
        physicalDeckTangent (actualChartVelocity p j.point u) := by
    unfold actualChartVelocity
    exact original_material_chart_velocity_deck p j.point u h.fields h.fieldsDeck
  have hs : temporalGramForcingEntry p (registeredCKLowerJet j) g=temporalGramForcingEntry p j g := by
    funext k
    unfold temporalGramForcingEntry
    dsimp only
    rw [original_actual_temporal_mixed_rows_deck p j h hΓ,original_actual_temporal_mixed_rows_deck p j h hΓ,
      original_material_deck_pair_invariant]
    simp only [registeredCKLowerJet,hv,original_material_curvature_deck,original_material_deck_pair_invariant]
  let wrap (f : Fin 6→ℝ) : Fin (4+6)→ℝ :=
    Fin.addCases (m:=4) (n:=6) (Fin.cases (g.ds_gss/2) g.a) f
  exact congrArg wrap hs

theorem original_actual_temporal_rhs_deck (p : ChartParameters) (j : LowerCKJet) (g : CKForcing)
    (h : DeckLowerAdmissibility p j) (hΓ : ActualConnectionDeckNeighborhood p (j.point,j.sRate)) :
    analyticCKRHS p (registeredCKLowerJet j) g=analyticCKRHS p j g := by
  have hL : localJetRemainder (movingActualMark p) (actualPairConnection p)
      (registeredCKLowerJet j).angular=localJetRemainder (movingActualMark p) (actualPairConnection p) j.angular :=
    original_actual_lower_mark_remainder_deck p j.angular h.marked hΓ
  let wrap (r : ℝ) : Fin 13→ℝ :=
    Fin.addCases (m:=10) (n:=3) (lowerGramRight p j g) ![g.registerP,-g.registerPY-r,g.completion]
  calc
    _ = wrap (localJetRemainder (movingActualMark p) (actualPairConnection p)
        (registeredCKLowerJet j).angular) := by
      unfold analyticCKRHS
      rw [original_actual_temporal_gram_rhs_deck p j g h hΓ]
      rfl
    _ = wrap (localJetRemainder (movingActualMark p) (actualPairConnection p) j.angular) := congrArg wrap hL
    _ = _ := rfl

theorem original_actual_temporal_solved_ordinary_deck
    (p : ChartParameters) (j : LowerCKJet) (g : CKForcing) (N : Tangent)
    (h : DeckLowerAdmissibility p j) (hΓ : ActualConnectionDeckNeighborhood p (j.point,j.sRate))
    (hD : (analyticCKMatrix p j N).det≠0)
    (hD' : (analyticCKMatrix p (registeredCKLowerJet j) (physicalDeckTangent N)).det≠0) :
    solvedOrdinaryCK p (registeredCKLowerJet j) g (physicalDeckTangent N)=
      registeredDeckRate (solvedOrdinaryCK p j g N) := by
  have hA : solvedCovariantCK p (registeredCKLowerJet j) g (physicalDeckTangent N)=
      originalRegisteredOffsetTwist (solvedCovariantCK p j g N) := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      ((analyticCKMatrix p (registeredCKLowerJet j) (physicalDeckTangent N)).isUnit_iff_isUnit_det.mpr
        (isUnit_iff_ne_zero.mpr hD'))
    rw [solved_CK_rows_exact _ _ _ _ hD',original_actual_temporal_rhs_deck p j g h hΓ]
    have hR := original_actual_CK_measured_matrix_deck p j N (solvedCovariantCK p j g N) h
    rw [←LinearMap.toMatrix'_mulVec,←LinearMap.toMatrix'_mulVec,
      actual_CK_matrix_represents_readout,actual_CK_matrix_represents_readout,
      solved_CK_rows_exact _ _ _ _ hD] at hR
    exact hR.symm
  have hG := (original_actual_CK_connection_and_derivative_deck p (j.point,j.sRate) 0 hΓ).1
  change decodedConnectionCorrection p (registeredDeck j.point) (registeredDeckRate j.sRate)=
    registeredDeckRate (decodedConnectionCorrection p j.point j.sRate) at hG
  unfold solvedOrdinaryCK
  rw [hA]
  change offsetDirection (originalRegisteredOffsetTwist (solvedCovariantCK p j g N)) -
      decodedConnectionCorrection p (registeredDeck j.point) (registeredDeckRate j.sRate)=_
  rw [hG]
  change literalDeckRateCLM (offsetDirection (solvedCovariantCK p j g N)) -
      literalDeckRateCLM (decodedConnectionCorrection p j.point j.sRate)=
    literalDeckRateCLM (offsetDirection (solvedCovariantCK p j g N)-decodedConnectionCorrection p j.point j.sRate)
  rw [map_sub]

#print axioms original_actual_temporal_mixed_rows_deck
#print axioms original_actual_temporal_gram_rhs_deck
#print axioms original_actual_temporal_rhs_deck
#print axioms original_actual_temporal_solved_ordinary_deck
end SAQG.Sections.Gravity.MaterialGramConnection
