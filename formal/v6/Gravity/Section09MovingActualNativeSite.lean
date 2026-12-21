import Gravity.Section09MovingNativeMaskCollar

/-! The direct common-domain Site with the actual varying immersion, not
a second copy of its coefficients. The twisted angular return is literal. -/
noncomputable section
open Set
set_option autoImplicit false
namespace SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9

def actualCurrentMovingSite (p : ChartParameters) (f : LiftedTube→FieldOffsets)
    (R : MovingInput→CorrectionBackgroundProfile) : Site MovingInput :=
  ⟨p,hActualHistory f,R,originalMaterialSpacetimeDirections⟩

theorem original_actual_current_site_history_at_both_moves
    (p : ChartParameters) (f : LiftedTube→FieldOffsets)
    (R : MovingInput→CorrectionBackgroundProfile) (ψ Φ : Coord→Coord) (x : Coord) :
    (actualCurrentMovingSite p f R).X (hNormalizedSite x) =
      normalizedActualHistoryPoint f x ∧
    (actualCurrentMovingSite p f R).X (hActualAxialMap ψ (hNormalizedSite x)) =
      normalizedActualHistoryPoint f (ψ x) ∧
    (actualCurrentMovingSite p f R).X (hActualAxialMap Φ (hNormalizedSite x)) =
      normalizedActualHistoryPoint f (Φ x) :=
  ⟨rfl,original_Hamilton_actual_normalized_moved_history f ψ x,
    original_Hamilton_actual_normalized_moved_history f Φ x⟩

theorem original_actual_current_site_respects_registered_angular_twist
    (p : ChartParameters) (f : LiftedTube→FieldOffsets)
    (R : MovingInput→CorrectionBackgroundProfile) (q : LiftedTube)
    (h : f (materialAngularDeck q)=originalRegisteredOffsetTwist (f q)) :
    (actualCurrentMovingSite p f R).X (hNormalizedSite (normalizedPhysicalSite q+latticeVector angularLattice)) =
      registeredDeck ((actualCurrentMovingSite p f R).X (hNormalizedSite (normalizedPhysicalSite q))) :=
  original_normalized_actual_history_deck f q h

#print axioms original_actual_current_site_history_at_both_moves
#print axioms original_actual_current_site_respects_registered_angular_twist
end SAQG.Sections.Gravity.Smooth9.RingMask
