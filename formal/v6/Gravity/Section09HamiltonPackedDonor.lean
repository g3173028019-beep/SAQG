import Gravity.Section09HamiltonPackedCarrier
import Gravity.Section09MovingSplitNativeRows
import Gravity.Section09MovingTargetAtlas

/-! The already weighted donor W and moved axial displacement have an
actual smooth periodization. The small ball is enlarged by the native
coordinate displacement, which accounts for *both* arguments of the
target support. There is no second multiplication of W by a partition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter Metric Matrix
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

def nativeLiftWeight (θ : TorusCover→ℝ) (q : MovingInput) : ℝ :=
  θ (spacetimeChart q.1)

def packedNativeDonorLocal (Ψ : TorusCover→TorusCover)
    (W : MovingInput→MovingInput) (ξ : MovingInput→Fin 4→ℝ)
    (x : TorusCover) : PackedSectionSlot→ℝ :=
  packedInteriorTangent x (W (hNormalizedSite x)) (ξ (hNormalizedSite (Ψ x)))

def periodizedNativeDonor (Ψ : TorusCover→TorusCover)
    (W : MovingInput→MovingInput) (ξ : MovingInput→Fin 4→ℝ)
    (x : TorusCover) : PackedSectionSlot→ℝ :=
  periodize (fun y : ℝ×Coord=>packedNativeDonorLocal Ψ W ξ y.2) (0,x)

theorem original_packed_native_donor_local_smooth (Ψ : TorusCover→TorusCover)
    (W : MovingInput→MovingInput) (ξ : MovingInput→Fin 4→ℝ)
    (hΨ : ContDiff ℝ ∞ Ψ) (hW : ContDiff ℝ ∞ W) (hξ : ContDiff ℝ ∞ ξ) :
    ContDiff ℝ ∞ (packedNativeDonorLocal Ψ W ξ) := by
  have hs : ContDiff ℝ ∞ hNormalizedSite :=
    spacetimeChart.symm.contDiff.prodMk contDiff_const
  have hw := hW.comp hs
  have ha : ContDiff ℝ ∞ packedMaterialAngle :=
    (contDiff_apply ℝ (fun _ : Fin 4=>ℝ) 3).mul contDiff_const
  have hrot := original_registered_slots_rotation_smooth.comp
    (ha.prodMk (contDiff_snd.comp hw))
  have hax := packedAxialLinear.toContinuousLinearMap.contDiff.comp (hξ.comp (hs.comp hΨ))
  apply contDiff_pi.mpr
  intro j
  rcases j with (j|j)
  · rcases j with (j|j)
    · rcases j with (j|j)
      · exact (originalMaterialSpacetimeDual j).contDiff.comp hw
      · exact (contDiff_apply ℝ (fun _ : Fin 13=>ℝ) j).comp hrot
    · exact (contDiff_apply ℝ (fun _ : Fin 4=>ℝ) j).comp hax
  · exact (contDiff_const (c:=(0:ℝ)))

theorem original_native_lift_weight_support (θ : TorusCover→ℝ) (q : MovingInput)
    (h : q∈tsupport (nativeLiftWeight θ)) : spacetimeChart q.1∈tsupport θ :=
  tsupport_comp_subset_preimage θ (spacetimeChart.continuous.comp continuous_fst) h

theorem original_normalized_donor_two_supports (θ : TorusCover→ℝ)
    (Φ : TorusCover→TorusCover) (x : TorusCover) :
    hNormalizedSite x ∈ transportedTargetSupport (hActualAxialMap Φ) (nativeLiftWeight θ) →
      Φ x∈tsupport θ ∨ x∈tsupport θ := by
  intro h
  rcases h with h|h
  · left
    change hActualAxialMap Φ (hNormalizedSite x)∈tsupport (nativeLiftWeight θ) at h
    rw [original_Hamilton_normalized_moved_site] at h
    simpa only [hNormalizedSite,spacetimeChart.apply_symm_apply] using original_native_lift_weight_support θ _ h
  · right
    simpa only [hNormalizedSite,spacetimeChart.apply_symm_apply] using original_native_lift_weight_support θ _ h

theorem original_packed_donor_displacement_support
    (θ : TorusCover→ℝ) (Ψ Φ : TorusCover→TorusCover)
    (left : Function.LeftInverse Φ Ψ) (right : Function.RightInverse Φ Ψ)
    (c : TorusCover) (r ε : ℝ) (pε : 0≤ε) (support : tsupport θ ⊆ closedBall c r)
    (disp : ∀ x,dist (Ψ x) x ≤ ε) (x : TorusCover) (out : x∉closedBall c (r+ε)) :
    hNormalizedSite x ∉ transportedTargetSupport (hActualAxialMap Φ) (nativeLiftWeight θ) ∧
    hNormalizedSite (Ψ x) ∉ transportedTargetSupport (hActualAxialMap Φ) (nativeLiftWeight θ) := by
  constructor
  · intro hx
    apply out
    rcases original_normalized_donor_two_supports θ Φ x hx with hx | hx
    · have D : dist x (Φ x)≤ε := by
        have H := disp (Φ x)
        rwa [right x] at H
      have H := (dist_triangle x (Φ x) c).trans (add_le_add D (support hx))
      exact mem_closedBall.mpr (by simpa [add_comm] using H)
    · exact mem_closedBall.mpr ((mem_closedBall.mp (support hx)).trans (by linarith))
  · intro hx
    apply out
    rcases original_normalized_donor_two_supports θ Φ (Ψ x) hx with hx | hx
    · rw [left x] at hx
      exact mem_closedBall.mpr ((mem_closedBall.mp (support hx)).trans (by linarith))
    · have D : dist x (Ψ x)≤ε := by rw [dist_comm]; exact disp x
      have H := (dist_triangle x (Ψ x) c).trans (add_le_add D (support hx))
      exact mem_closedBall.mpr (by simpa [add_comm] using H)

section Actual
variable {L : Moving9.Site MovingInput} {O : Set MovingInput}

theorem original_Hamilton_actual_donor_piece_is_smooth_periodic
    (valid : L.Valid O) [DecidablePred (·∈O)]
    (Ψ Φ : TorusCover→TorusCover) (left : Function.LeftInverse Φ Ψ)
    (right : Function.RightInverse Φ Ψ)
    (smoothΨ : ContDiff ℝ ∞ Ψ) (continuousΦ : Continuous (hActualAxialMap Φ))
    (e : Fin 4→MovingInput→L[ℝ]ℝ)
    (θ : TorusCover→ℝ) (h : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ)
    (inside : transportedTargetSupport (hActualAxialMap Φ) (nativeLiftWeight θ)⊆O)
    (metric : ∀ q∈O,MaterialSmoothRows
      (actualMaterialTensorPullback (hActualAxialMap Φ) L.d e (targetMetricShare (nativeLiftWeight θ) h)) q)
    (mark : ∀ q∈O,ContDiffAt ℝ ∞ (targetMarkShare (nativeLiftWeight θ) m) q)
    (c : TorusCover) (r ε : ℝ) (pε : 0≤ε)
    (support : tsupport θ ⊆ closedBall c r) (disp : ∀ y,dist (Ψ y) y≤ε)
    (small : r+ε<1/2) :
    let u := actualMaterialTensorPullback (hActualAxialMap Φ) L.d e (targetMetricShare (nativeLiftWeight θ) h)
    let v := targetMarkShare (nativeLiftWeight θ) m
    let W := extendCorrectionByZero O (L.correction u v)
    let ξ := extendCorrectionByZero O (L.shift u v)
    ContDiff ℝ ∞ (periodizedNativeDonor Ψ W ξ) ∧
    (∀ x k,periodizedNativeDonor Ψ W ξ (x+torusLattice k)=periodizedNativeDonor Ψ W ξ x) ∧
    (∀ x k,x-latticeVector k∈closedBall c (r+ε) →
      periodizedNativeDonor Ψ W ξ x=packedNativeDonorLocal Ψ W ξ (x-latticeVector k)) ∧
    (∀ x,x∉translates c (r+ε) → periodizedNativeDonor Ψ W ξ x=0) := by
  intro u v W ξ
  have sm := valid.original_target_split_correction_smooth (hActualAxialMap Φ) continuousΦ e
    (nativeLiftWeight θ) h m inside metric mark
  have Z (x : TorusCover) (out : x∉closedBall c (r+ε)) :
      packedNativeDonorLocal Ψ W ξ x=0 := by
    obtain ⟨A,B⟩ := original_packed_donor_displacement_support θ Ψ Φ left right c r ε pε support disp x out
    have wa := (valid.original_split_correction_zero_off_transported_support
      (hActualAxialMap Φ) continuousΦ e (nativeLiftWeight θ) h m A).1.eq_of_nhds
    have wb := (valid.original_split_correction_zero_off_transported_support
      (hActualAxialMap Φ) continuousΦ e (nativeLiftWeight θ) h m B).2.eq_of_nhds
    change W (hNormalizedSite x)=0 at wa
    change ξ (hNormalizedSite (Ψ x))=0 at wb
    change packedInteriorLinear x (W (hNormalizedSite x),ξ (hNormalizedSite (Ψ x)))=0
    rw [wa,wb]
    exact map_zero (packedInteriorLinear x)
  let F := fun y : ℝ×Coord=>packedNativeDonorLocal Ψ W ξ y.2
  have mF : ContDiff ℝ ∞ F :=
    (original_packed_native_donor_local_smooth Ψ W ξ smoothΨ sm.1 sm.2).comp contDiff_snd
  have zF : ∀ (x : ℝ) (y : Coord),y∉closedBall c (r+ε)→F (x,y)=0 := fun _ y hy=>Z y hy
  refine ⟨(periodize_smooth F c (r+ε) mF zF).comp (contDiff_const.prodMk contDiff_id),?_,?_,?_⟩
  · intro x k
    exact periodize_periodic F k 0 x
  · intro x k hx
    exact periodize_chart_readback F small zF 0 x k hx
  · intro x hx
    exact periodize_zero_exterior F c (r+ε) zF 0 x hx
end Actual

#print axioms original_packed_native_donor_local_smooth
#print axioms original_packed_donor_displacement_support
#print axioms original_Hamilton_actual_donor_piece_is_smooth_periodic
end SAQG.Sections.Gravity.Hamilton09

