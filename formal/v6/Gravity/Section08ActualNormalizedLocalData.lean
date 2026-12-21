import Gravity.Section08ActualNormalizedTestTransport
import Gravity.Section08ActualNormalizedMeshPopulation
import Gravity.Section08ActualNormalizedChartConnection

/-! One source-derived normalized local field carrier. Its chosen
inverse, exact metric, actual tangent and normal connection are shared
by the metric bounds, mesh fit and actual compact scalar test. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 680

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

structure ActualNormalizedLocalFields (G : PhysicalGeodesicHistory R) (t : ℝ) (c : Coord)
    (J : Coord≃L[ℝ]Coord) (m D r τ : ℝ) where
  Ξ : Coord→Coord
  smooth : ContDiff ℝ ∞ Ξ
  zero : Ξ c=0
  inverse : ∀ x∈closedBall c (r/4),G.normalizedMasterChart t c J (Ξ x)=x
  lip : ∀ x∈closedBall c (r/4),∀ y∈closedBall c (r/4),‖Ξ x-Ξ y‖≤2*‖x-y‖
  anchor : ∀ x∈closedBall c (r/4),‖Ξ x‖≤2*‖x-c‖
  tangent : ∀ x∈ball c (r/4),‖fderiv ℝ Ξ x‖≤2 ∧ Function.Surjective (fderiv ℝ Ξ x)
  secant : ∀ x∈closedBall c (r/4),∀ y∈closedBall c (r/4),
    ‖Ξ x-Ξ y-(x-y)‖≤(4/3:ℝ)*(τ+‖G.Γ (t,c)‖*r)*‖x-y‖
  metricSmooth : ContDiff ℝ 2 (G.normalizedMasterMetric t c J)
  metricCenter : G.normalizedMasterMetric t c J 0=flatPairContinuous
  metricAxis : ∀ y∈closedBall (0:Coord) (r/2),
    ‖G.normalizedMasterMetric t c J y-flatPairContinuous‖≤m ∧
    ∀ v,‖fderiv ℝ (G.normalizedMasterMetric t c J) y v‖≤D*r*‖v‖

theorem original_actual_normalized_local_field_data
    (G : PhysicalGeodesicHistory R) (K : Set NormalChartParameters) (compact : IsCompact K)
    (hg : ContDiff ℝ 2 G.g) (hΓ : ContDiff ℝ 2 G.Γ) (m : ℝ) (hm : 0<m) :
    ∃ D≥0,∃ r₀>0,∀ p∈K,∀ J : Coord≃L[ℝ]Coord,∀ τ≥0,
      ‖(J : Coord→L[ℝ]Coord)-ContinuousLinearMap.id ℝ Coord‖≤τ →
      ‖(J : Coord→L[ℝ]Coord)‖≤3/2 → ‖(J.symm : Coord→L[ℝ]Coord)‖≤2 →
      G.g p=chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous →
      ∀ r>0,r≤r₀ → ‖G.Γ p‖*r≤1/4 → Nonempty (ActualNormalizedLocalFields G p.1 p.2 J m D r τ) := by
  obtain ⟨D,D0,B⟩ := G.normalizedMasterMetric_compact_bounds K compact hg hΓ
  let r₀ := min 1 (m/(D+1))
  have pd : 0<D+1 := by linarith only [D0]
  refine ⟨D,D0,r₀,lt_min (by norm_num) (div_pos hm pd),?_⟩
  intro p hp J τ τ0 near j l eq r hr le small
  obtain ⟨Ξ,S,z,E,L,M,T⟩ := original_actual_normalized_inverse_on_working_collar (G.Γ p) p.2 r hr small J j
  obtain ⟨C,center,bounds⟩ := B p hp J l eq
  have r1 : r≤1 := le.trans (min_le_left _ _)
  have dr : D*r≤m := by
    have H := (le_div_iff₀ pd).mp (le.trans (min_le_right _ _))
    linarith only [H,hr.le]
  refine ⟨⟨Ξ,S,z,E,L,M,fun x hx=>⟨(T x hx).1,(T x hx).2.2⟩,
    actual_normalized_inverse_residual_secants (G.Γ p) p.2 r τ hr τ0 small J l near Ξ E M,C,center,?_⟩⟩
  intro y hy
  have Y := bounds y (closedBall_subset_closedBall (by linarith only [r1]) hy)
  have Hy : ‖y‖≤r/2 := by simpa only [mem_closedBall_iff_norm,sub_zero] using hy
  have hY : ‖y‖≤1 := by linarith only [Hy,r1]
  have hR : ‖y‖≤r := by linarith only [Hy,hr.le]
  have sq : ‖y‖^2≤r := by nlinarith only [hR,mul_le_mul_of_nonneg_left hY (norm_nonneg y)]
  exact ⟨Y.1.trans ((mul_le_mul_of_nonneg_left sq D0).trans dr),fun v=>
    (Y.2 v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR D0) (norm_nonneg _))⟩

theorem ActualNormalizedLocalFields.actual_same_compact_test_in_chart
    {G : PhysicalGeodesicHistory R} {t : ℝ} {c : Coord} {J : Coord≃L[ℝ]Coord} {m D r τ : ℝ}
    (X : ActualNormalizedLocalFields G t c J m D r τ)
    (small : ‖G.Γ (t,c)‖*r≤1/4) (inv : ‖(J.symm : Coord→L[ℝ]Coord)‖≤2)
    (u : Coord→ℝ) (s : ContDiff ℝ ∞ u) (K : HasCompactSupport u) (sub : tsupport u⊆ball c (r/4)) :
    let f := G.normalizedMasterChart t c J
    let U := ball c (r/4)
    let V := ball (0:Coord) (r/2) ∩ f ⁻¹' U
    let w := actualNormalChartTransportTest V f u
    IsOpen V ∧ X.Ξ '' U=V ∧ InjOn X.Ξ U ∧ ContDiff ℝ ∞ w ∧
      HasCompactSupport w ∧ tsupport w⊆X.Ξ '' tsupport u ∧ U.indicator (w ∘ X.Ξ)=u := by
  intro f U V w
  obtain ⟨op,img,inj,C,compact,_,W⟩ := actual_normalized_working_inverse_test (G.Γ (t,c)) c r small J inv X.Ξ X.smooth
    X.inverse X.anchor u s K sub
  have right : RightInvOn f X.Ξ V := by
    intro y hy
    have hy' : y∈X.Ξ '' U := (show X.Ξ '' U=V from img).symm ▸ hy
    rcases hy' with ⟨x,hx,rfl⟩
    change X.Ξ (f (X.Ξ x))=X.Ξ x
    rw [show f (X.Ξ x)=x from X.inverse x (ball_subset_closedBall hx)]
  have H := actual_chart_test_support_in_true_image U V X.Ξ f right X.smooth.continuous.continuousOn u K sub
  exact ⟨op,img,inj,C,compact,H,W⟩

#print axioms original_actual_normalized_local_field_data
#print axioms ActualNormalizedLocalFields.actual_same_compact_test_in_chart
end
end SAQG.Sections.Gravity.ReggeInterpolation
