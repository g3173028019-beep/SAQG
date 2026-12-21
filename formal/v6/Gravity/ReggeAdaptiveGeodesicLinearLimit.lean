import Gravity.ReggeAdaptiveSampledLimit
import Gravity.ReggeRegisteredGeodesicArea

/-! The true first variation of the short-geodesic intrinsic weighted
action has the physical adaptive linearized weak limit, without a
max-scale hinge count. This is the flat-background variation, not a
nonlinear Einstein limit. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1100000

theorem physical_adaptive_geodesic_sampled_first_variation
    {Q T E H : ℕ→Type}
    [∀ n,Fintype (Q n)] [∀ n,Fintype (T n)] [∀ n,Fintype (E n)] [∀ n,Fintype (H n)]
    [∀ n,DecidableEq (Q n)] [∀ n,DecidableEq (H n)]
    (R : PhysicalFiniteRefinement Q T E H) (patch : Set Coord) (φ : Coord→ℝ)
    (Ash : UniformCausalShape R) (L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    (A : PhysicalRefinementTest R patch φ C) (p : Coord→EdgeMetric Coord)
    (hp : ContDiff ℝ 2 p) (hSym : ∀ x u v,p x u v=p x v u)
    (hLip : metricLipschitzOn p patch L) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (z : ∀ n,H n→Ref 2) (M N κ Lt : ℝ) (hM : 0≤M) (hN : 0≤N) (hκ : 0≤κ) (hLt : 0≤Lt)
    (geom : PhysicalAdaptiveTaylorScope R p z M N κ)
    (lip_test : ∀ x y,|φ x-φ y|≤Lt*‖x-y‖) (sample_in_triangle : ∀ n h,z n h∈solid 2)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (path : ∀ n h,GeodesicHingePath (R.registry n) h p) :
    Tendsto (fun n => deriv (R.geodesicSampledAction p φ z path (fun n h => (path n h).intrinsicArea) n) 0)
      atTop
      (𝓝 (invariantVolumeFactor*
        (∫ x,classicalFlatScalar inverseBackground (fun y i j => p y (axis i) (axis j)) x*φ x))) := by
  have he : (fun n => deriv (R.geodesicSampledAction p φ z path
      (fun n h => (path n h).intrinsicArea) n) 0)=R.sampledLinearHingeSum p φ z := by
    funext n
    exact (R.geodesicIntrinsicSampledAction_first_deriv p φ z path n).deriv
  rw [he]
  exact physical_adaptive_sampled_from_affine_cancellation R patch φ Ash L C hL hC A p hp hSym
    hLip hφ hc z M N κ Lt hM hN hκ hLt geom lip_test sample_in_triangle U hU scope

#print axioms physical_adaptive_geodesic_sampled_first_variation
end
end SAQG.Sections.Gravity.ReggeInterpolation
