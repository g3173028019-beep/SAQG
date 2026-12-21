import Gravity.Section09HamiltonPackedDonor

/-! Genuine transverse support of the native target weight. Projection
into the registered four-plane controls both actual moved arguments
without requiring validity along the full offset cylinder. -/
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

theorem original_normalized_donor_localized_two_supports (θ : TorusCover→ℝ)
    (wgt : MovingInput→ℝ)
    (projected : ∀ q∈tsupport wgt,spacetimeChart q.1∈tsupport θ)
    (Φ : TorusCover→TorusCover) (x : TorusCover) :
    hNormalizedSite x ∈ transportedTargetSupport (hActualAxialMap Φ) wgt →
      Φ x∈tsupport θ ∨ x∈tsupport θ := by
  intro h
  rcases h with h|h
  · left
    change hActualAxialMap Φ (hNormalizedSite x)∈tsupport wgt at h
    rw [original_Hamilton_normalized_moved_site] at h
    simpa only [hNormalizedSite,spacetimeChart.apply_symm_apply] using projected _ h
  · right
    simpa only [hNormalizedSite,spacetimeChart.apply_symm_apply] using projected _ h

theorem original_localized_packed_donor_displacement_support
    (θ : TorusCover→ℝ) (wgt : MovingInput→ℝ)
    (projected : ∀ q∈tsupport wgt,spacetimeChart q.1∈tsupport θ)
    (Ψ Φ : TorusCover→TorusCover)
    (left : Function.LeftInverse Φ Ψ) (right : Function.RightInverse Φ Ψ)
    (c : TorusCover) (r ε : ℝ) (pε : 0≤ε) (support : tsupport θ ⊆ closedBall c r)
    (disp : ∀ x,dist (Ψ x) x ≤ ε) (x : TorusCover) (out : x∉closedBall c (r+ε)) :
    hNormalizedSite x ∉ transportedTargetSupport (hActualAxialMap Φ) wgt ∧
    hNormalizedSite (Ψ x) ∉ transportedTargetSupport (hActualAxialMap Φ) wgt := by
  constructor
  · intro hx
    apply out
    rcases original_normalized_donor_localized_two_supports θ wgt projected Φ x hx with hx | hx
    · have D : dist x (Φ x)≤ε := by
        have H := disp (Φ x)
        rwa [right x] at H
      have H := (dist_triangle x (Φ x) c).trans (add_le_add D (support hx))
      exact mem_closedBall.mpr (by simpa [add_comm] using H)
    · exact mem_closedBall.mpr ((mem_closedBall.mp (support hx)).trans (by linarith))
  · intro hx
    apply out
    rcases original_normalized_donor_localized_two_supports θ wgt projected Φ (Ψ x) hx with hx | hx
    · rw [left x] at hx
      exact mem_closedBall.mpr ((mem_closedBall.mp (support hx)).trans (by linarith))
    · have D : dist x (Ψ x)≤ε := by rw [dist_comm]; exact disp x
      have H := (dist_triangle x (Ψ x) c).trans (add_le_add D (support hx))
      exact mem_closedBall.mpr (by simpa [add_comm] using H)


section Actual
variable {L : Moving9.Site MovingInput} {O : Set MovingInput}

theorem original_Hamilton_localized_donor_piece_is_smooth_periodic
    (valid : L.Valid O) [DecidablePred (·∈O)]
    (Ψ Φ : TorusCover→TorusCover) (left : Function.LeftInverse Φ Ψ)
    (right : Function.RightInverse Φ Ψ)
    (smoothΨ : ContDiff ℝ ∞ Ψ) (continuousΦ : Continuous (hActualAxialMap Φ))
    (e : Fin 4→MovingInput→L[ℝ]ℝ)
    (θ : TorusCover→ℝ) (wgt : MovingInput→ℝ)
    (projected : ∀ q∈tsupport wgt,spacetimeChart q.1∈tsupport θ)
    (h : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ)
    (inside : transportedTargetSupport (hActualAxialMap Φ) wgt⊆O)
    (metric : ∀ q∈O,MaterialSmoothRows
      (actualMaterialTensorPullback (hActualAxialMap Φ) L.d e (targetMetricShare wgt h)) q)
    (mark : ∀ q∈O,ContDiffAt ℝ ∞ (targetMarkShare wgt m) q)
    (c : TorusCover) (r ε : ℝ) (pε : 0≤ε)
    (support : tsupport θ ⊆ closedBall c r) (disp : ∀ y,dist (Ψ y) y≤ε)
    (small : r+ε<1/2) :
    let u := actualMaterialTensorPullback (hActualAxialMap Φ) L.d e (targetMetricShare wgt h)
    let v := targetMarkShare wgt m
    let W := extendCorrectionByZero O (L.correction u v)
    let ξ := extendCorrectionByZero O (L.shift u v)
    ContDiff ℝ ∞ (periodizedNativeDonor Ψ W ξ) ∧
    (∀ x k,periodizedNativeDonor Ψ W ξ (x+torusLattice k)=periodizedNativeDonor Ψ W ξ x) ∧
    (∀ x k,x-latticeVector k∈closedBall c (r+ε) →
      periodizedNativeDonor Ψ W ξ x=packedNativeDonorLocal Ψ W ξ (x-latticeVector k)) ∧
    (∀ x,x∉translates c (r+ε) → periodizedNativeDonor Ψ W ξ x=0) := by
  intro u v W ξ
  have sm := valid.original_target_split_correction_smooth (hActualAxialMap Φ) continuousΦ e
    wgt h m inside metric mark
  have Z (x : TorusCover) (out : x∉closedBall c (r+ε)) :
      packedNativeDonorLocal Ψ W ξ x=0 := by
    obtain ⟨A,B⟩ := original_localized_packed_donor_displacement_support θ wgt projected Ψ Φ left right c r ε pε support disp x out
    have wa := (valid.original_split_correction_zero_off_transported_support
      (hActualAxialMap Φ) continuousΦ e wgt h m A).1.eq_of_nhds
    have wb := (valid.original_split_correction_zero_off_transported_support
      (hActualAxialMap Φ) continuousΦ e wgt h m B).2.eq_of_nhds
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


#print axioms original_localized_packed_donor_displacement_support
#print axioms original_Hamilton_localized_donor_piece_is_smooth_periodic
end SAQG.Sections.Gravity.Hamilton09

