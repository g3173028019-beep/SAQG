import Gravity.Section08ActualPartialGramPopulation
import Gravity.ReggeRegisteredFrozenCone

/-! Uniform rest normal, physical conormal and centered frame on the
actual recharted star. Derived from the true normalized lowered
facet Gram and exact same triangle vertices. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
noncomputable section
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 650

theorem actual_retained_lower_margin_normal_conormal
    (A : AdjacentSpacelikeFacet) (i : TriangleLabel) (a m : ℝ) (ha : 0<a) (hm : 0<m)
    (L : ActualNormalizedLowerFaceMargins (A.lowerChart i) (lowerLabel i) a m) :
    ‖A.normal‖≤(Real.sqrt (85/1000:ℝ))⁻¹*(‖tilt‖+(3^2*‖flatPairContinuous‖*‖tilt‖)/m) ∧
    ‖A.facet.triangleConormal i‖≤Real.sqrt (3^2/m) := by
  let F := A.lowerChart i
  have ht : ‖F.tangent‖≤3*a := F.toProperParam.tangent_norm_le_dimensions a ha.le L.normalized_spokes
  refine ⟨A.normal_norm_of_lower_facet_coercive i a 3 m ha hm (by norm_num) ht L.normalized_coercive,?_⟩
  rw [A.conormal_is_lower]
  have H := F.physical_conormal_norm_sq_of_coercive (lowerLabel i) a m 3 hm ht L.normalized_coercive
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 (H.trans_eq (Real.sq_sqrt (by positivity)).symm)

theorem actual_centeredRestFrame_bound_from_actual_plane (P : PhysicalNormalPlane)
    (a M N : ℝ) (ha : 0<a) (ht : ‖P.triangle.tangent‖≤2*a) (normal : ‖P.n‖≤M) (conormal : ‖P.m‖≤N) :
    ∀ k,‖P.centeredRestFrame a k‖≤max 2 (max M N) := by
  have hs (k : Fin 2) : ‖a⁻¹ • P.triangle.tangent (refAxis k)‖≤2 := by
    have H := (P.triangle.tangent.le_opNorm (refAxis k)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (refAxis_norm_le_one k)).trans ht)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr ha.le)).trans_eq (by field_simp [ha.ne'])
  intro k
  fin_cases k
  · exact (hs 0).trans (le_max_left _ _)
  · exact (hs 1).trans (le_max_left _ _)
  · change ‖P.physical ⟨1,0⟩‖≤_
    rw [show P.physical ⟨1,0⟩=P.n by simp [PhysicalNormalPlane.physical]]
    exact normal.trans ((le_max_left _ _).trans (le_max_right _ _))
  · change ‖P.physical ⟨0,1⟩‖≤_
    rw [show P.physical ⟨0,1⟩=P.m by simp [PhysicalNormalPlane.physical]]
    exact conormal.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem actual_plane_triangle_tangent_of_one_incident_cell (P : PhysicalNormalPlane)
    (X : PlaneIncidence P) (a : ℝ) (ha : 0≤a) (w : X.after.h≤a) :
    ‖P.triangle.tangent‖≤2*a := by
  apply P.triangle.tangent_norm_le_dimensions a ha
  intro q
  rw [←P.triangle.vertex_spoke,←X.afterHingeVertex_physical,←X.afterHingeVertex_physical]
  exact (X.after.side_length_le _ _).trans w

#print axioms actual_retained_lower_margin_normal_conormal
#print axioms actual_centeredRestFrame_bound_from_actual_plane
#print axioms actual_plane_triangle_tangent_of_one_incident_cell
end
end SAQG.Sections.Gravity.ReggeInterpolation
