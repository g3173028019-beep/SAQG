import Gravity.Section08ActualRetainedNormalizedTube
import Gravity.Section08ActualNormalizedSecondJetUniform
import Gravity.Section08ActualRetainedPhysicalAnchorCollar

/-! From the true normalized metric's bounded second axes and small
first jet on one chart, provide all genuine straight-moment, affine
residual and derivative-drift inputs on the actual O(a_h) star patch.
Constants do not depend on a mesh level or selected hinge. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP SimplexStokes
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 700

theorem actual_normal_patch_physical_estimates
    (g : Coord→EdgeMetric Coord) (C : ContDiff ℝ 2 g)
    (x : Coord) (a r R D B : ℝ) (a0 : 0≤a) (r0 : 0≤r) (R0 : 0≤R) (D0 : 0≤D) (B0 : 0≤B)
    (ball : closedBall x (R*a)⊆closedBall (0:Coord) (r/2))
    (jet : ∀ y∈closedBall (0:Coord) (r/2),‖g y-flatPairContinuous‖≤D*‖y‖^2 ∧
      ∀ v,‖fderiv ℝ g y v‖≤D*r*‖v‖)
    (second : ∀ i j : Fin 4,∀ y∈closedBall (0:Coord) (r/2),
      ‖fderiv ℝ (fderiv ℝ (fun p=>g p (axis i) (axis j))) y‖≤B) :
    let θ := fun y=>g y-g x
    let patch := closedBall x (R*a)
    ‖g x-flatPairContinuous‖≤D*r^2 ∧
    Continuous (affineTaylorResidual θ x) ∧ Differentiable ℝ θ ∧
    ∀ y∈patch,
      ‖g y-g x‖≤(D*R)*a*r ∧ ‖affineTaylorResidual g x y‖≤(16*B*R^2)*a^2 ∧
      ∀ u v,‖fderiv ℝ (fun z=>θ z u v) y-fderiv ℝ (fun z=>θ z u v) x‖≤(16*B*R)*a*‖u‖*‖v‖ := by
  intro θ patch
  have cx : x∈patch := mem_closedBall_self (mul_nonneg R0 a0)
  have xx : x∈closedBall (0:Coord) (r/2) := ball cx
  have xn : ‖x‖≤r := by
    have E : ‖x‖≤r/2 := by simpa only [mem_closedBall_iff_norm,sub_zero] using xx
    linarith only [E,r0]
  have first := actual_metricLip_from_directional_norm g (C.of_le (by norm_num)) (closedBall (0:Coord) (r/2))
    (convex_closedBall _ _) (D*r) (mul_nonneg D0 r0) (fun y hy=>(jet y hy).2)
  have drift (i j : Fin 4) (x₁ : Coord) (hx₁ : x₁∈patch) (y₁ : Coord) (hy₁ : y₁∈patch) :
      ‖fderiv ℝ (fun z=>g z (axis i) (axis j)) y₁-fderiv ℝ (fun z=>g z (axis i) (axis j)) x₁‖≤B*‖y₁-x₁‖ :=
    actual_real_component_spatial_jet_drift _ ((C.clm_apply contDiff_const).clm_apply contDiff_const)
      (convex_closedBall _ _) B (second i j) (ball hx₁) (ball hy₁)
  have tail := actual_edgeMetric_affine_remainder_of_jet_drift g (C.of_le (by norm_num)) patch
    (convex_closedBall _ _) B B0 drift
  have Dr := actual_metric_jet_drift_for_arbitrary_tangents g (C.of_le (by norm_num)) patch B B0 drift
  have θC : ContDiff ℝ 2 θ := C.sub contDiff_const
  have rC : Continuous (affineTaylorResidual θ x) := by
    apply (actual_edgeMetric_C_from_smooth_axis_entries _ 0 ?_).continuous
    intro i j
    apply contDiff_zero.mpr
    change Continuous (fun y=>θ y (axis i) (axis j)-affineTaylorAt θ x y (axis i) (axis j))
    exact ((θC.continuous.clm_apply continuous_const).clm_apply continuous_const).sub
      (((affineTaylorAt_continuous θ x).clm_apply continuous_const).clm_apply continuous_const)
  refine ⟨(jet x xx).1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) xn 2) D0),
    rC,θC.differentiable (by norm_num),?_⟩
  intro y hy
  have H : ‖y-x‖≤R*a := mem_closedBall_iff_norm.mp hy
  have h1 : ‖g y-g x‖≤(D*R)*a*r := ((first x xx y (ball hy)).trans (mul_le_mul_of_nonneg_left H (mul_nonneg D0 r0))).trans_eq (by ring)
  have h2 : ‖affineTaylorResidual g x y‖≤(16*B*R^2)*a^2 := ((tail x cx y hy).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) H 2) (by positivity))).trans_eq (by ring)
  refine ⟨h1,h2,?_⟩
  intro u v
  have E (z : Coord) : fderiv ℝ (fun w=>θ w u v) z=fderiv ℝ (fun w=>g w u v) z := by
    change fderiv ℝ (fun w=>g w u v-g x u v) z=_
    exact ((((C.clm_apply contDiff_const).clm_apply contDiff_const).differentiable (by norm_num) z).hasFDerivAt.sub_const _).fderiv
  rw [E,E]
  exact ((Dr u v x cx y hy).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left H (by positivity)) (norm_nonneg _)) (norm_nonneg _))).trans_eq (by ring)

#print axioms actual_normal_patch_physical_estimates
end
end SAQG.Sections.Gravity.ReggeInterpolation
