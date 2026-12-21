import Gravity.MaterialCKRemainderDeck
import Gravity.MaterialCKMeasuredMatrixDeck
import Gravity.MaterialCKSpatialLowerOnly

/-! Exact early z/x Cauchy forcing is unchanged under the physical
registered turn when the prescribed scalars and freely chosen
completion readings are the same. The geometric nonlinear RHS,
including the endogenous L_s, is not prescribed independently. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1230000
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

private theorem deck_pair_add (a b : Tangent) :
    physicalDeckTangent (a+b)=physicalDeckTangent a+physicalDeckTangent b := by
  apply Prod.ext
  · rfl
  · change Ws*(a.2+b.2)*Ws=(Ws*a.2*Ws)+(Ws*b.2*Ws)
    rw [Matrix.mul_add,Matrix.add_mul]

private theorem spatial_lower_return (p : ChartParameters) (j : LowerCKJet)
    (h : DeckLowerAdmissibility p j) (i k : Fin 3) :
    actualLowerSpatial p (registeredCKLowerJet j) i k=physicalDeckTangent (actualLowerSpatial p j i k) := by
  change actualChartVelocity p (registeredDeck j.point) (registeredDeckRate (j.spatialSecond i k)) +
      secondForm (movingLaboratory p) (movingU p) (movingInv p)
        (registeredDeckRate (j.spatialRate i)) (registeredDeckRate (j.spatialRate k)) (registeredDeck j.point)=
      physicalDeckTangent (actualChartVelocity p j.point (j.spatialSecond i k)+
        secondForm (movingLaboratory p) (movingU p) (movingInv p) (j.spatialRate i) (j.spatialRate k) j.point)
  unfold actualChartVelocity
  rw [original_material_chart_velocity_deck p j.point (j.spatialSecond i k) h.fields h.fieldsDeck,
    original_material_second_form_deck _ _ _ _ (h.curveFields i),deck_pair_add]

theorem original_actual_spatial_gram_rhs_deck (p : ChartParameters) (j : LowerCKJet)
    (h : DeckLowerAdmissibility p j) (g : SpatialStageForcing) (s i k : Fin 3) :
    spatialStageGramForcing p (registeredCKLowerJet j) g s i k=
      spatialStageGramForcing p j g s i k := by
  have hv (u : MovingInput) :
      actualChartVelocity p (registeredDeck j.point) (registeredDeckRate u)=
        physicalDeckTangent (actualChartVelocity p j.point u) :=
    original_material_chart_velocity_deck p j.point u h.fields h.fieldsDeck
  unfold spatialStageGramForcing
  dsimp only
  rw [spatial_lower_return p j h,spatial_lower_return p j h,original_material_deck_pair_invariant]
  simp only [registeredCKLowerJet,hv,original_material_curvature_deck,original_material_deck_pair_invariant]

theorem original_actual_spatial_mark_rhs_deck (p : ChartParameters) (j : LowerCKJet)
    (h : DeckLowerAdmissibility p j) (g : SpatialStageForcing) (s : Fin 3)
    (hΓ : ActualConnectionDeckNeighborhood p (j.point,j.spatialRate s)) :
    spatialStageMarkForcing p (registeredCKLowerJet j) g s=
      spatialStageMarkForcing p j g s := by
  have hd := original_actual_lower_mark_remainder_deck p (spatialStageMarkJet j s) h.marked hΓ
  change -g.pRowY-localJetRemainder (movingActualMark p) (actualPairConnection p)
      (registeredAngularJet (spatialStageMarkJet j s))=
    -g.pRowY-localJetRemainder (movingActualMark p) (actualPairConnection p) (spatialStageMarkJet j s)
  rw [hd]

attribute [local irreducible] spatialStageGramForcing spatialStageMarkForcing

theorem original_actual_early_full_forcing_deck (p : ChartParameters) (j : LowerCKJet)
    (h : DeckLowerAdmissibility p j) (g : SpatialStageForcing)
    (hz : ActualConnectionDeckNeighborhood p (j.point,j.spatialRate 0))
    (hx : ActualConnectionDeckNeighborhood p (j.point,j.spatialRate 1)) :
    originalZStageRhs p (registeredCKLowerJet j) g=originalZStageRhs p j g ∧
    originalXStageRhs p (registeredCKLowerJet j) g=originalXStageRhs p j g := by
  constructor
  · unfold originalZStageRhs
    rw [original_actual_spatial_gram_rhs_deck p j h g 0 2 2,
      original_actual_spatial_mark_rhs_deck p j h g 0 hz]
  · unfold originalXStageRhs
    rw [original_actual_spatial_gram_rhs_deck p j h g 1 0 0,
      original_actual_spatial_gram_rhs_deck p j h g 1 0 2,
      original_actual_spatial_gram_rhs_deck p j h g 1 2 2,
      original_actual_spatial_mark_rhs_deck p j h g 1 hx]

#print axioms original_actual_spatial_gram_rhs_deck
#print axioms original_actual_spatial_mark_rhs_deck
#print axioms original_actual_early_full_forcing_deck
end SAQG.Sections.Gravity.MaterialGramConnection
