import Gravity.Section08ActualNormalizedInverse

/-! The very same normalized chart and its physical working inverse
carry each localized compact scalar, with no independent target-chart
choice and no assumption about smooth zero extension. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 700

theorem actual_normalized_working_inverse_test
    (γ : Connection Coord) (c : Coord) (r : ℝ) (small : ‖γ‖*r≤1/4)
    (J : Coord≃L[ℝ]Coord) (j : ‖(J.symm : Coord→L[ℝ]Coord)‖≤2)
    (Ξ : Coord→Coord) (smooth : ContDiff ℝ ∞ Ξ)
    (eq : ∀ y∈closedBall c (r/4),(quadraticMetricChart γ c ∘ J.symm) (Ξ y)=y)
    (size : ∀ y∈closedBall c (r/4),‖Ξ y‖≤2*‖y-c‖)
    (u : Coord→ℝ) (s : ContDiff ℝ ∞ u) (K : HasCompactSupport u)
    (sub : tsupport u⊆ball c (r/4)) :
    let f := quadraticMetricChart γ c ∘ J.symm
    let U := ball c (r/4)
    let V := ball (0:Coord) (r/2) ∩ f ⁻¹' U
    let w := actualNormalChartTransportTest V f u
    IsOpen V ∧ Ξ '' U=V ∧ InjOn Ξ U ∧ ContDiff ℝ ∞ w ∧
      HasCompactSupport w ∧ tsupport w⊆V ∧ U.indicator (w ∘ Ξ)=u := by
  intro f U V w
  have fs : ContDiff ℝ ∞ f :=
    (quadraticMetricChart_smooth _ _ _).comp (J.symm : Coord→L[ℝ]Coord).contDiff
  have op : IsOpen V := isOpen_ball.inter (isOpen_ball.preimage fs.continuous)
  have left (x : Coord) (hx : x∈U) : f (Ξ x)=x := eq x (ball_subset_closedBall hx)
  have forward : MapsTo Ξ U V := by
    intro x hx
    have Q : ‖x-c‖<r/4 := by simpa only [U,mem_ball,dist_eq_norm] using hx
    exact ⟨mem_ball_zero_iff.mpr ((size x (ball_subset_closedBall hx)).trans_lt (by linarith only [Q])),
      by change f (Ξ x)∈U; rwa [left x hx]⟩
  have reverse : MapsTo f V U := fun _ hy=>hy.2
  have sm (v : Coord) (hv : v∈ball (0:Coord) (r/2)) : ‖J.symm v‖≤r := by
    exact (((J.symm : Coord→L[ℝ]Coord).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right j (norm_nonneg _))).trans
      (by linarith only [mem_ball_zero_iff.mp hv])
  have right (y : Coord) (hy : y∈V) : Ξ (f y)=y := by
    have a : Ξ (f y) ∈ V := forward hy.2
    have L := quadraticMetricChart_coLip γ c (J.symm (Ξ (f y))) (J.symm y) r
      (sm _ a.1) (sm _ hy.1)
    change (1-‖γ‖*r)*‖J.symm (Ξ (f y))-J.symm y‖≤‖f (Ξ (f y))-f y‖ at L
    rw [left _ hy.2,sub_self,norm_zero] at L
    exact J.symm.injective (sub_eq_zero.mp (norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right L (by linarith only [small]))))
  have img : Ξ '' U=V := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact forward hx
    · exact fun hy=>⟨f y,hy.2,right y hy⟩
  have inj : InjOn Ξ U := by
    intro x hx y hy E
    rw [←left x hx,←left y hy,E]
  exact ⟨op,img,inj,actual_normal_chart_test_transport U V Ξ f op forward reverse left right
    smooth.continuous.continuousOn fs.contDiffOn u s K sub⟩

#print axioms actual_normalized_working_inverse_test
end
end SAQG.Sections.Gravity.ReggeInterpolation
