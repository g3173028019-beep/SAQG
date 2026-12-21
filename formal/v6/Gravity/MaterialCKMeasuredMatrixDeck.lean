import Gravity.MaterialCKPhysicalSecondDeck
import Gravity.MaterialCKMarkCovectorDeck
import Gravity.MaterialCKSpatialCompletions

/-! Registered linear Cauchy operator at the actual native coordinates.
Transporting a lower jet and its measured completion gives precisely
the same physical equations with the off-block column reflection.
This is a statement about the real stage matrices, not that the
arbitrary chosen finite forcing and extra readings are periodic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1260000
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

def registeredCKLowerJet (j : LowerCKJet) : LowerCKJet :=
  ⟨registeredDeck j.point, registeredDeckRate j.sRate,
    fun i=>registeredDeckRate (j.spatialRate i),
    fun i k=>registeredDeckRate (j.spatialSecond i k),
    fun i=>registeredDeckRate (j.mixedSecond i)⟩

private theorem physical_deck_tangent_add (a b : Tangent) :
    physicalDeckTangent (a+b)=physicalDeckTangent a+physicalDeckTangent b := by
  apply Prod.ext
  · rfl
  · change Ws*(a.2+b.2)*Ws=(Ws*a.2*Ws)+(Ws*b.2*Ws)
    rw [Matrix.mul_add,Matrix.add_mul]

private theorem offset_native_reflection (w : FieldOffsets) :
    offsetDirection (originalRegisteredOffsetTwist w)=registeredDeckRate (offsetDirection w) := rfl

/-- Native camera/chart conditions needed to analytically differentiate
the exact physical seam, independent of any acceleration solution. -/
structure DeckLowerAdmissibility (p : ChartParameters) (j : LowerCKJet) : Prop where
  fields : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point
  fieldsDeck : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (registeredDeck j.point)
  curveFields : ∀ i : Fin 3, ∀ᶠ s in 𝓝 (0:ℝ),
    AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (straight j.point (j.spatialRate i) s) ∧
    AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      (straight (registeredDeck j.point) (registeredDeckRate (j.spatialRate i)) s)
  marked : ∀ᶠ z in 𝓝 (j.point,j.spatialRate 2),
    AnalyticAt ℝ (movingActualMark p) z ∧ AnalyticAt ℝ (movingActualMark p) (markDeckPoint z) ∧
    (∀ᶠ q in 𝓝 z,
      DifferentiableAt ℝ (movingU p) q.1 ∧ DifferentiableAt ℝ (movingU p) (registeredDeck q.1))

private theorem actual_lower_spatial_at_deck (p : ChartParameters) (j : LowerCKJet)
    (h : DeckLowerAdmissibility p j) (i k : Fin 3) :
    actualLowerSpatial p (registeredCKLowerJet j) i k=physicalDeckTangent (actualLowerSpatial p j i k) := by
  change actualChartVelocity p (registeredDeck j.point) (registeredDeckRate (j.spatialSecond i k)) +
      secondForm (movingLaboratory p) (movingU p) (movingInv p)
        (registeredDeckRate (j.spatialRate i)) (registeredDeckRate (j.spatialRate k)) (registeredDeck j.point)=
      physicalDeckTangent (actualChartVelocity p j.point (j.spatialSecond i k)+
        secondForm (movingLaboratory p) (movingU p) (movingInv p) (j.spatialRate i) (j.spatialRate k) j.point)
  unfold actualChartVelocity
  rw [original_material_chart_velocity_deck p j.point (j.spatialSecond i k) h.fields h.fieldsDeck,
    original_material_second_form_deck _ _ _ _ (h.curveFields i),physical_deck_tangent_add]

theorem original_actual_CK_measured_matrix_deck
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (w : FieldOffsets)
    (h : DeckLowerAdmissibility p j) :
    actualCKMap p (registeredCKLowerJet j) (physicalDeckTangent N) (originalRegisteredOffsetTwist w)=
      actualCKMap p j N w := by
  have hV (u : MovingInput) :
      actualChartVelocity p (registeredDeck j.point) (registeredDeckRate u)=
        physicalDeckTangent (actualChartVelocity p j.point u) :=
    original_material_chart_velocity_deck p j.point u h.fields h.fieldsDeck
  have hQ := original_material_angular_corrected_Q_deck p j.angular (offsetDirection w) h.marked
  have hMd := h.marked.self_of_nhds
  have hP := (original_material_mark_P_S_covectors_deck p (j.point,j.spatialRate 2) (offsetDirection w)
    hMd.1.differentiableAt hMd.2.1.differentiableAt hMd.2.2).1
  funext i
  rw [actual_CK_map_entries,actual_CK_map_entries,offset_native_reflection]
  induction i using Fin.addCases (m:=10) (n:=3) with
  | left i =>
    simp only [Fin.addCases_left,lowerGramLeft]
    induction i using Fin.addCases (m:=4) (n:=6) with
    | left t =>
      simp only [Fin.addCases_left]
      cases t using Fin.cases with
      | zero =>
        simpa only [Fin.cases_zero,registeredCKLowerJet,hV] using
          original_material_deck_pair_invariant p.κ (actualChartVelocity p j.point (offsetDirection w))
            (actualChartVelocity p j.point j.sRate)
      | succ k =>
        simpa only [Fin.cases_succ,registeredCKLowerJet,hV] using
          original_material_deck_pair_invariant p.κ (actualChartVelocity p j.point (offsetDirection w))
            (actualChartVelocity p j.point (j.spatialRate k))
    | right k =>
      simp only [Fin.addCases_right,actual_lower_spatial_at_deck p j h]
      change 2*targetPair p.κ
          (actualChartVelocity p (registeredDeck j.point) (registeredDeckRate (offsetDirection w)))
          (physicalDeckTangent (actualLowerSpatial p j (threeSpatialPairs k).1 (threeSpatialPairs k).2))=_
      rw [hV,original_material_deck_pair_invariant]
  | right i =>
    fin_cases i
    · exact hP
    · exact hQ
    · change targetPair p.κ
            (actualChartVelocity p (registeredDeck j.point) (registeredDeckRate (offsetDirection w)))
            (physicalDeckTangent N)=_
      rw [hV,original_material_deck_pair_invariant]
      rfl

theorem original_actual_early_completed_z_x_deck
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (w : FieldOffsets)
    (h : DeckLowerAdmissibility p j) :
    originalZCompleted p (registeredCKLowerJet j) (physicalDeckTangent N) *ᵥ
      originalRegisteredOffsetTwist w=originalZCompleted p j N *ᵥ w ∧
    originalXCompleted p (registeredCKLowerJet j) (physicalDeckTangent N) *ᵥ
      originalRegisteredOffsetTwist w=originalXCompleted p j N *ᵥ w := by
  have he := original_actual_CK_measured_matrix_deck p j N w h
  rw [←LinearMap.toMatrix'_mulVec,←LinearMap.toMatrix'_mulVec,
    actual_CK_matrix_represents_readout,actual_CK_matrix_represents_readout] at he
  constructor
  · funext i
    exact congrFun he (originalZRowOrder i)
  · funext i
    exact congrFun he (originalXRowOrder i)

#print axioms original_actual_CK_measured_matrix_deck
#print axioms original_actual_early_completed_z_x_deck
end SAQG.Sections.Gravity.MaterialGramConnection
