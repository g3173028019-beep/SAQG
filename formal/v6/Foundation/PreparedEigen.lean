import Foundation.PreparedWork

/-! The normalized state whose physical rank-one weight we compute really
is a canonical bound eigenstate. This scalar normalization is carried
out on its complete planar operator graph. -/
set_option autoImplicit false
namespace SAQG.Foundation.PreparedWork
open AreaHilbert LogPolar PlanarResolvent PlanarSelfAdjoint CanonicalBoundRoot ContactAnalysis

theorem scale_graphEigen (G : Submodule ℂ (PlanarL2 × PlanarL2))
    (P : PlanarL2 →L[ℂ] PlanarL2) (J c : ℂ) (r : PlanarL2)
    (h : (r,J • P r) ∈ G) : (c • r, J • P (c • r)) ∈ G := by
  have hs : (c • r,c • (J • P r)) ∈ G := G.smul_mem c h
  have h₁ : P (c • r) = c • P r := map_smul P c r
  have h₂ : J • P (c • r) = c • (J • P r) :=
    (congrArg (fun v : PlanarL2 => J • v) h₁).trans (smul_comm J c (P r))
  exact (congrArg (fun v : PlanarL2 => (c • r,v) ∈ G) h₂).mpr hs

set_option maxHeartbeats 500000 in
theorem boundVector_in_shifted_graph {w lam d : ℝ} (hw : 0 < w)
    (hl : 0 < lam) (hd : 0 < d) (a₁ a₂ : ℝ) :
    (boundVector hw hl hd a₁ a₂, planarPrepared hw a₁ a₂) ∈ ShiftedPlanarDomain lam d :=
  (planarResolvent_is_inverse hl.le hd _ _).mpr rfl

theorem boundVector_eigen_shifted {w lam d : ℝ} (hw : 0 < w)
    (hl : 0 < lam) (hd : 0 < d) (a₁ a₂ J : ℝ)
    (hroot : 1 = J * physicalGapKernel lam d (a₁^2+a₂^2) w) :
    (boundVector hw hl hd a₁ a₂,
      (J : ℂ) • preparedP hw a₁ a₂ (boundVector hw hl hd a₁ a₂)) ∈ ShiftedPlanarDomain lam d := by
  have h := boundVector_in_shifted_graph hw hl hd a₁ a₂
  have hr := boundVector_preparedP hw hl hd a₁ a₂ J hroot
  exact (congrArg (fun v : PlanarL2 => (boundVector hw hl hd a₁ a₂,v) ∈ ShiftedPlanarDomain lam d) hr).mpr h

theorem normalizedBound_shifted {w lam d : ℝ} (hw : 0 < w)
    (hl : 0 < lam) (hd : 0 < d) (a₁ a₂ J : ℝ)
    (hroot : 1 = J * physicalGapKernel lam d (a₁^2+a₂^2) w) :
    (normalizedBound hw hl hd a₁ a₂,
      (J : ℂ) • preparedP hw a₁ a₂ (normalizedBound hw hl hd a₁ a₂)) ∈ ShiftedPlanarDomain lam d :=
  scale_graphEigen _ _ (J : ℂ) (((‖boundVector hw hl hd a₁ a₂‖⁻¹ : ℝ)) : ℂ) _
    (boundVector_eigen_shifted hw hl hd a₁ a₂ J hroot)

theorem normalizedBound_eigen {w lam d : ℝ} (hw : 0 < w)
    (hl : 0 < lam) (hd : 0 < d) (a₁ a₂ E₀ J : ℝ)
    (hroot : 1 = J * physicalGapKernel lam d (a₁^2+a₂^2) w) :
    ((normalizedBound hw hl hd a₁ a₂),
      (boundEnergy E₀ J d : ℂ) • normalizedBound hw hl hd a₁ a₂) ∈
      canonicalHamiltonianGraph hw a₁ a₂ lam E₀ J :=
  (bound_graph_matches_shifted hw hl.ne' a₁ a₂ E₀ J _).mpr
    (normalizedBound_shifted hw hl hd a₁ a₂ J hroot)

end SAQG.Foundation.PreparedWork
