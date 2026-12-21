import Gravity.MaterialCKPhysicalSecondDeck
import Gravity.MaterialOffsetDecode

/-! Original §9 actual decoded connection respects the registered
angular transition. The target second form transforms by Ws as proved
from the field, and uniqueness of the actual offset decoder removes
any arbitrary chart correction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.MaterialExterior (originalRegisteredOffsetTwist)

theorem original_nonzero_decoder_offset_injective (p : ChartParameters) (q : MovingInput)
    (hD : (offsetDecodedMatrix p q).det≠0) : Function.Injective (offsetTangentLinear p q) := by
  intro v w hv
  have h := Matrix.mulVec_injective_iff_isUnit.mpr
    ((offsetDecodedMatrix p q).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hD))
  apply h
  change offsetDecodedMatrix p q *ᵥ v=offsetDecodedMatrix p q *ᵥ w
  rw [offsetDecodedMatrix_eval,offsetDecodedMatrix_eval,hv]

theorem original_actual_decoded_connection_deck
    (p : ChartParameters) (q v : MovingInput)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (h' : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (registeredDeck q))
    (hD : (offsetDecodedMatrix p q).det≠0)
    (hD' : (offsetDecodedMatrix p (registeredDeck q)).det≠0)
    (hline : ∀ᶠ s in 𝓝 (0:ℝ),
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (straight q v s) ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p)
        (straight (registeredDeck q) (registeredDeckRate v) s)) :
    decodedConnectionCorrection p (registeredDeck q) (registeredDeckRate v)=
      registeredDeckRate (decodedConnectionCorrection p q v) := by
  let a := decodedOffsetLift p q (secondForm (movingLaboratory p) (movingU p) (movingInv p) v v q)
  let b := decodedOffsetLift p (registeredDeck q)
    (secondForm (movingLaboratory p) (movingU p) (movingInv p)
      (registeredDeckRate v) (registeredDeckRate v) (registeredDeck q))
  have ha : offsetDirection a=decodedConnectionCorrection p q v := rfl
  have hb : offsetDirection b=decodedConnectionCorrection p (registeredDeck q) (registeredDeckRate v) := rfl
  have hflip : offsetDirection (originalRegisteredOffsetTwist a)=registeredDeckRate (offsetDirection a) := rfl
  have he : b=originalRegisteredOffsetTwist a := by
    apply original_nonzero_decoder_offset_injective p (registeredDeck q) hD'
    change targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (offsetDirection b) (registeredDeck q)=
      targetVelocity (movingLaboratory p) (movingU p) (movingInv p)
        (offsetDirection (originalRegisteredOffsetTwist a)) (registeredDeck q)
    rw [hflip,ha,hb,decoded_connection_correction_exact _ _ _ h' hD',
      original_material_chart_velocity_deck _ _ _ h h',
      decoded_connection_correction_exact _ _ _ h hD, original_material_second_form_deck _ _ _ _ hline]
  rw [←hb,←ha,he,hflip]

#print axioms original_nonzero_decoder_offset_injective
#print axioms original_actual_decoded_connection_deck
end SAQG.Sections.Gravity.MaterialGramConnection
