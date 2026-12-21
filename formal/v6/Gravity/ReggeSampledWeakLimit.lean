import Gravity.ReggeHingeQuadrature

/-! Move from the exact proper-triangle distribution test to the point
sampling of the manuscript. The count and shape bounds are genuine
mesh data, and the linear weak limit itself is the one already obtained
from the actual measurable finite mesh selector. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section

variable {Q T E H : ℕ→Type}

theorem physical_sampled_linearized_weak_limit
    [∀ n, Fintype (Q n)] [∀ n, Fintype (T n)] [∀ n, Fintype (E n)]
    [∀ n, Fintype (H n)] [∀ n, DecidableEq (H n)]
    (R : PhysicalFiniteRefinement Q T E H) (patch : Set Coord) (φ : Coord → ℝ)
    (L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    (A : PhysicalRefinementTest R patch φ C) (p : Coord → EdgeMetric Coord)
    (hp : Continuous p)
    (hComp : ∀ i j : Fin 4, ContDiff ℝ 2 (fun x => p x (axis i) (axis j)))
    (hSym : ∀ x u v, p x u v=p x v u) (hLip : metricLipschitzOn p patch L)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (z : ∀ n,H n→Ref 2) (Lt B K Count : ℝ) (hLt : 0≤Lt) (hB : 0≤B) (hK : 0≤K)
    (lip_test : ∀ x y, |φ x-φ y|≤Lt*‖x-y‖)
    (sample_in_triangle : ∀ n h, z n h∈solid 2)
    (tangent_size : ∀ n h,
      ‖(physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle.tangent‖≤B*A.maxScale n)
    (defect_size : ∀ n h, |(R.registry n).defect p h|≤K*(A.maxScale n)^2)
    (count : ∀ n, ((Fintype.card (H n) : ℕ):ℝ)*(A.maxScale n)^4≤Count) :
    Tendsto (R.sampledLinearHingeSum p φ z) atTop
      (𝓝 (invariantVolumeFactor*
        (∫ x, classicalFlatScalar inverseBackground (fun y i j => p y (axis i) (axis j)) x*φ x))) := by
  let diff := fun n => R.sampledLinearHingeSum p φ z n-R.testedLinearHingeSum p φ n
  have hErr := physical_sampled_hinge_error R p φ hφ.continuous z Lt B K Count
    hLt hB hK lip_test A.maxScale A.scale_nonnegative sample_in_triangle tangent_size defect_size count
  have hZero : Tendsto diff atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) hErr
      (by simpa only [mul_zero] using tendsto_const_nhds.mul A.scale_tends_zero)
  have hWeak := physical_bulk_linearized_weak_limit R patch φ L C hL hC A p hp hComp hSym hLip hφ hc
  convert hZero.add hWeak using 1
  · funext n
    simp [diff]
  · simp

end
end SAQG.Sections.Gravity.ReggeInterpolation
