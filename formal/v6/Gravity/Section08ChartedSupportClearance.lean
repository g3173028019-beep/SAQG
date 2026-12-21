import Gravity.Section08TransportedLocalWeakFlux
import Gravity.Section08ActualNormalChartTest

/-! A real positive old-coordinate collar survives in the new chart.
Control is on a whole affine simplex face, not just its sampled
center, and exact transformed test support lies inside the image of
the old complete compact support. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2400000

theorem actual_chart_test_support_in_true_image
    (U V : Set Coord) (Ψ inv : Coord→Coord)
    (right : RightInvOn inv Ψ V) (coord : ContinuousOn Ψ U)
    (u : Coord→ℝ) (compact : HasCompactSupport u) (inside : tsupport u⊆U) :
    tsupport (actualNormalChartTransportTest V inv u)⊆Ψ '' tsupport u := by
  let W := actualNormalChartTransportTest V inv u
  have H := compact.image_of_continuousOn (coord.mono inside)
  apply H.isClosed.closure_subset_iff.mpr
  intro y hy
  have hyV : y∈V := by
    by_contra hn
    exact hy (Set.indicator_of_notMem hn _)
  refine ⟨inv y,subset_tsupport u ?_,right hyV⟩
  intro he
  exact hy (by simp [actualNormalChartTransportTest,hyV,he])

theorem ProperParam.actual_whole_face_sample_image_error {d : ℕ}
    (P Q : ProperParam d) (Ψ : Coord→Coord) (v : Ref d) (hv : v∈solid d)
    (A : ℝ) (hA : 0≤A)
    (vertices : ∀ j,Q.vertex j=Ψ (P.vertex j))
    (lip : ∀ j,‖Ψ (P.vertex j)-Ψ (P.embed v)‖≤A*‖P.vertex j-P.embed v‖) :
    ‖Q.embed v-Ψ (P.embed v)‖≤A*‖P.tangent‖ := by
  have e : (∑ j : Option (Fin d),baryWeight v j • Ψ (P.embed v))=Ψ (P.embed v) := by
    rw [←Finset.sum_smul,baryWeight_total,one_smul]
  rw [Q.embed_barycentric,←e,←Finset.sum_sub_distrib]
  simp only [vertices,←smul_sub]
  have B (j : Option (Fin d)) : ‖P.vertex j-P.embed v‖≤‖P.tangent‖ := by
    have D := solid_norm_sub_le_one (reference_vertex_in_solid j) hv
    change ‖P.embed (simplexRefVertex j)-P.embed v‖≤_
    rw [show P.embed (simplexRefVertex j)-P.embed v=P.tangent (simplexRefVertex j-v) by simp [ProperParam.embed,map_sub]]
    exact (P.tangent.le_opNorm _).trans (by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left D (norm_nonneg P.tangent)))
  calc
    _ ≤ ∑ j : Option (Fin d),‖baryWeight v j • (Ψ (P.vertex j)-Ψ (P.embed v))‖ := norm_sum_le _ _
    _ ≤ ∑ j : Option (Fin d),baryWeight v j*(A*‖P.tangent‖) := by
      apply Finset.sum_le_sum
      intro j _
      have h := barycentric_partition_nonnegative hv j
      rw [norm_smul,Real.norm_of_nonneg h]
      exact mul_le_mul_of_nonneg_left ((lip j).trans (mul_le_mul_of_nonneg_left (B j) hA)) h
    _ = _ := by rw [←Finset.sum_mul,baryWeight_total,one_mul]

theorem actual_dropped_cell_gives_strict_source_clearance
    (S : AffineCell) (a : ℝ) (hS : S.h≤a) (c : Coord) (s r : ℝ)
    (drop : ¬closedBall S.base S.h⊆ball c r)
    (x y : Coord) (inside : x∈ball c s) (nearCell : y∈closedBall S.base S.h) :
    r-(s+2*a)≤‖y-x‖ := by
  by_contra! H
  apply drop
  have Hy : y∈ball c (r-2*a) := by
    rw [mem_ball,dist_eq_norm] at inside ⊢
    have Q := norm_add_le (y-x) (x-c)
    rw [show y-x+(x-c)=y-c by abel] at Q
    linarith
  exact original_affine_cell_retained_by_inner_ball c y (r-2*a) r a (by linarith) S hS Hy nearCell

theorem actual_recharted_entire_face_disjoint_from_true_image_test {d : ℕ}
    (P Q : ProperParam d) (Ψ : Coord→Coord) (K : Set Coord)
    (ε A m : ℝ) (hA : 0≤A) (hm : 0≤m)
    (bound : A*‖P.tangent‖<m*ε)
    (vertices : ∀ i,Q.vertex i=Ψ (P.vertex i))
    (oldSpace : ∀ x∈K,∀ v∈solid d,ε≤‖P.embed v-x‖)
    (coLip : ∀ x∈K,∀ v∈solid d,m*‖P.embed v-x‖≤‖Ψ (P.embed v)-Ψ x‖)
    (lip : ∀ v∈solid d,∀ j,‖Ψ (P.vertex j)-Ψ (P.embed v)‖≤A*‖P.vertex j-P.embed v‖) :
    Disjoint (Ψ '' K) (Q.embed '' solid d) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨x,hx,rfl⟩ ⟨v,hv,Eq⟩
  have q := P.actual_whole_face_sample_image_error Q Ψ v hv A hA vertices (lip v hv)
  rw [Eq,norm_sub_rev] at q
  have E := (mul_le_mul_of_nonneg_left (oldSpace x hx v hv) hm).trans (coLip x hx v hv)
  exact (not_lt_of_ge (E.trans q)) bound

#print axioms actual_chart_test_support_in_true_image
#print axioms ProperParam.actual_whole_face_sample_image_error
#print axioms actual_dropped_cell_gives_strict_source_clearance
#print axioms actual_recharted_entire_face_disjoint_from_true_image_test
end
end SAQG.Sections.Gravity.ReggeInterpolation
