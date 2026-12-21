import Gravity.ReggeSampledWeakLimit
import Gravity.ReggeDefectScale

/-! The paper's point-sampled *linearized* formula, with the quadratic
defect-scale proved from actual affine cancellation and local first
Taylor-component drift. Its normal coordinate and genuinely nonlinear
angle/area remainder inputs are not replaced by this result. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section

variable {Q T E H : ℕ→Type}

def PhysicalFiniteRefinement.hingeSample (R : PhysicalFiniteRefinement Q T E H)
    (z : ∀ n,H n→Ref 2) (n : ℕ) (h : H n) : Coord :=
  (physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle.embed (z n h)

structure ActualSampledTaylorScope (R : PhysicalFiniteRefinement Q T E H)
    (patch : Set Coord) (φ : Coord → ℝ) (C : ℝ)
    (A : PhysicalRefinementTest R patch φ C) (p : Coord→EdgeMetric Coord)
    (z : ∀ n,H n→Ref 2) (M N κ : ℝ) where
  localPatch : ∀ n,H n→Set Coord
  convex : ∀ n h, Convex ℝ (localPatch n h)
  geometry : ∀ n h, LocalPhysicalHingeScale (R.registry n) h (R.hingeSample z n h)
    (localPatch n h) (A.maxScale n) C M N
  residual_continuity : ∀ n h, Continuous (affineTaylorResidual p (R.hingeSample z n h))
  component_drift : ∀ n h u v x, x∈localPatch n h →
    ‖fderiv ℝ (fun y => p y u v) x-fderiv ℝ (fun y => p y u v) (R.hingeSample z n h)‖≤
      κ*A.maxScale n*‖u‖*‖v‖

private def componentEval (u v : Coord) : EdgeMetric Coord →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousLinearMap.apply ℝ (Coord →L[ℝ] ℝ) u)

theorem physical_sampled_from_affine_cancellation
    [∀ n, Fintype (Q n)] [∀ n, Fintype (T n)] [∀ n, Fintype (E n)]
    [∀ n, Fintype (H n)] [∀ n, DecidableEq (H n)]
    (R : PhysicalFiniteRefinement Q T E H) (patch : Set Coord) (φ : Coord → ℝ)
    (Ashape : UniformCausalShape R) (L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    (A : PhysicalRefinementTest R patch φ C) (p : Coord → EdgeMetric Coord)
    (hp : ContDiff ℝ 2 p) (hSym : ∀ x u v,p x u v=p x v u) (hLip : metricLipschitzOn p patch L)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (z : ∀ n,H n→Ref 2) (M N κ Lt B Count : ℝ)
    (hM : 0≤M) (hN : 0≤N) (hκ : 0≤κ) (hLt : 0≤Lt) (hB : 0≤B)
    (scope : ActualSampledTaylorScope R patch φ C A p z M N κ)
    (lip_test : ∀ x y, |φ x-φ y|≤Lt*‖x-y‖)
    (sample_in_triangle : ∀ n h, z n h∈solid 2)
    (tangent_size : ∀ n h,
      ‖(physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle.tangent‖≤B*A.maxScale n)
    (count : ∀ n, ((Fintype.card (H n) : ℕ):ℝ)*(A.maxScale n)^4≤Count) :
    Tendsto (R.sampledLinearHingeSum p φ z) atTop
      (𝓝 (invariantVolumeFactor*
        (∫ x, classicalFlatScalar inverseBackground (fun y i j => p y (axis i) (axis j)) x*φ x))) := by
  let K := (Ashape.maxStar:ℝ)*(48*κ*C^2*M*N)
  have hK : 0≤K := by positivity
  have hComp (i j : Fin 4) : ContDiff ℝ 2 (fun x => p x (axis i) (axis j)) := by
    change ContDiff ℝ 2 ((componentEval (axis i) (axis j)) ∘ p)
    exact (componentEval (axis i) (axis j)).contDiff.comp hp
  have hD : Differentiable ℝ p := hp.differentiable (by norm_num)
  apply physical_sampled_linearized_weak_limit R patch φ L C hL hC A p hp.continuous
    hComp hSym hLip hφ hc z Lt B K Count hLt hB hK lip_test sample_in_triangle tangent_size _ count
  intro n h
  have hh := physical_linear_defect_scale_two (R.registry n) h p (R.hingeSample z n h)
    (scope.localPatch n h) (A.maxScale n) C M N κ (scope.geometry n h)
    hκ (scope.convex n h) hp.continuous (scope.residual_continuity n h) (hD _) (fun x _ => hD x)
    (fun u v x hx => scope.component_drift n h u v x hx) hSym
  have hn : ((R.registry n).walk h).length ≤ Ashape.maxStar := Ashape.star_bound n h
  have hk : 0≤48*κ*C^2*M*N := by positivity
  apply hh.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hk) (sq_nonneg _)

end
end SAQG.Sections.Gravity.ReggeInterpolation
