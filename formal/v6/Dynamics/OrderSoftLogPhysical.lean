import Dynamics.OrderRegularPart
import Dynamics.OrderCommonSoftLog

/-! Connect the explicitly conditional soft-log statement to the original
matched moving and rigid Gaussian comparisons of this section. -/
namespace SAQG.Full.Dynamics
open Filter Set MeasureTheory SAQG.Quantum
open SAQG.Full.Dynamics.ComplianceCone
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_matched_regular_difference_with_common_soft_log {ι : Type*}
    [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (M x a b d L μ ν k : ℝ) (hM : 0<M) (hx : 0<x)
    (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ i, d≤S.mass i^2) (hs : baseVisibleSpread S)
    (hμ : 0<μ) (hν : 0<ν) (C D : ℝ → ℝ)
    (hcut : Tendsto (fun z => C z-D z) (𝓝[>] (0:ℝ)) (𝓝 k)) :
    let F := M*guideWorkJ S.dynamics x a b/(4*Real.pi)
    ∃! r : ℝ, x+guideF S.dynamics 0<r ∧
      rectangleCompliance a b r=8*Real.pi*guideWorkJ S.dynamics x a b ∧
      Tendsto (fun z =>
        withSoftLog (fun t => (complianceExposureKernel S M x a b t)⁻¹) C L μ z -
        withSoftLog (fun t => (bareMatchedRigidResponse M a b r t)⁻¹) D L ν z)
        (𝓝[>] (0:ℝ))
        (𝓝 ((measuredNuCoefficient S M x a b d hd hg 1-
          matchedRigidCoefficient M a b r 1)/F^2 + L*Real.log (ν/μ) + k)) := by
  intro F
  obtain ⟨r, ⟨hr, hm, hlim⟩, _⟩ :=
    actual_compliance_rigid_regular_difference S M x a b d hM hx ha hb hd hg hs
  obtain ⟨r₀, _, hU⟩ := real_measured_unique_rigid_control S.dynamics x a b d hx ha hb hd
    (S.dynamics_gap d hg) (measuredSpread_implies_visible_levels S hs)
  refine ⟨r, ⟨hr, hm, ?_⟩, fun t ht => (hU t ⟨ht.1,ht.2.1⟩).trans
    (hU r ⟨hr,hm⟩).symm⟩
  exact same_soft_log_regular_limit _ _ C D L μ ν _ k hμ hν hlim hcut

#print axioms actual_matched_regular_difference_with_common_soft_log
end
end SAQG.Full.Dynamics
