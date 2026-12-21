import Gravity.Section09HamiltonActualAxialInverse
import Gravity.Section09HamiltonDirectPackedRead
import Gravity.Section09HamiltonPackedNativeLine

/-! Actual common normalized forward and inverse. The inverse is the
already-constructed smooth periodic inverse of the very same axial
coordinate block read by the packed physical forward map. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Set Filter Function Metric
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

variable {E ACarrier : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup ACarrier] [Module ℝ ACarrier] [UniformSpace ACarrier]

def commonPackedAxialState
    (S : RealTorusCinf PackedSectionSlot E) (A : RealTorusCinf (Fin 4) ACarrier) (x : E) : ACarrier :=
  periodicLinearRouteOf S A packedForwardAxisRead x

def commonPackedAxialAdvance
    (S : RealTorusCinf PackedSectionSlot E) (A : RealTorusCinf (Fin 4) ACarrier) (x : E) :
    TorusCover→TorusCover :=
  actualDeckAdvance A (commonPackedAxialState S A x)

def commonPackedAxialInverse
    (S : RealTorusCinf PackedSectionSlot E) (A : RealTorusCinf (Fin 4) ACarrier) (x : E) :
    TorusCover→TorusCover :=
  actualDeckAdvance A (packedActualAxialInverse A (commonPackedAxialState S A x))

theorem original_common_packed_axial_advance_is_true
    (S : RealTorusCinf PackedSectionSlot E) (A : RealTorusCinf (Fin 4) ACarrier) (x : E) :
    commonPackedAxialAdvance S A x=packedNativeAxialCover (S.read x) := by
  funext q
  unfold commonPackedAxialAdvance actualDeckAdvance commonPackedAxialState packedNativeAxialCover
  rw [periodicLinearRouteOf_exact]

theorem original_common_packed_axial_native_forward_is_true
    (S : RealTorusCinf PackedSectionSlot E) (A : RealTorusCinf (Fin 4) ACarrier) (x : E) :
    hActualAxialMap (commonPackedAxialAdvance S A x)=actualPackedCoordinates S id x := by
  rw [original_common_packed_axial_advance_is_true]
  rfl

theorem original_hActualAxialMap_composition (f g : TorusCover→TorusCover) :
    hActualAxialMap f ∘ hActualAxialMap g=hActualAxialMap (f ∘ g) := by
  funext x
  apply Prod.ext
  · change spacetimeChart.symm (f (spacetimeChart (spacetimeChart.symm (g (spacetimeChart x.1)))))=
      spacetimeChart.symm (f (g (spacetimeChart x.1)))
    rw [spacetimeChart.apply_symm_apply]
  · rfl

theorem original_hActualAxialMap_identity : hActualAxialMap id=id := by
  funext x
  apply Prod.ext
  · exact spacetimeChart.symm_apply_apply x.1
  · rfl

theorem original_hActualAxialMap_smooth (f : TorusCover→TorusCover) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (hActualAxialMap f) :=
  (spacetimeChart.symm.contDiff.comp (h.comp (spacetimeChart.contDiff.comp contDiff_fst))).prodMk
    contDiff_snd

theorem original_hActualAxialMap_coordinate_plane (f : TorusCover→TorusCover)
    (h : ContDiff ℝ ∞ f) (q : MovingInput) :
    RespectsMaterialCoordinatePlane (hActualAxialMap f)
      originalMaterialSpacetimeDirections originalMaterialSpacetimeDual q :=
  by
    have H : ContDiff ℝ ∞ (inChart spacetimeChart f) :=
      spacetimeChart.symm.contDiff.comp (h.comp spacetimeChart.contDiff)
    exact original_actual_spacetime_extension_respects_chart _ q (H.differentiable (by simp) q.1)

#print axioms original_common_packed_axial_advance_is_true
#print axioms original_common_packed_axial_native_forward_is_true
#print axioms original_hActualAxialMap_composition
end SAQG.Sections.Gravity.Hamilton09
