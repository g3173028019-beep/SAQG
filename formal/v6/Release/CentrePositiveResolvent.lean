import Release.ClosedMassFormRepresentation
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The actual graph-resolvent route supplies the spectral interval used
by continuous centre-evolution cutoffs. -/
namespace SAQG.Release.ShiftedMassSelfAdjoint
open ContinuousLinearMap Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 850000

variable {D H K : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem graphResolvent_positive (J : D →L[ℂ] H) :
    (graphResolvent J).IsPositive := by
  simpa [graphResolvent] using ContinuousLinearMap.isPositive_adjoint_comp_self J.adjoint

theorem graphInjection_norm_le (J : D →L[ℂ] H) (M : D →L[ℂ] K)
    (hG : ∀ d e, inner ℂ d e=inner ℂ (J d) (J e)+inner ℂ (M d) (M e)) : ‖J‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have hs := hG x x
  simp only [inner_self_eq_norm_sq_to_K] at hs
  norm_cast at hs
  simp only [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by linarith [sq_nonneg ‖M x‖])

theorem graphResolvent_norm_le (J : D →L[ℂ] H) (M : D →L[ℂ] K)
    (hG : ∀ d e, inner ℂ d e=inner ℂ (J d) (J e)+inner ℂ (M d) (M e)) :
    ‖graphResolvent J‖≤1 := by
  have hJ := graphInjection_norm_le J M hG
  have h := ContinuousLinearMap.norm_adjoint_comp_self J.adjoint
  rw [ContinuousLinearMap.adjoint_adjoint] at h
  rw [graphResolvent,h,LinearIsometryEquiv.norm_map]
  exact mul_le_one₀ hJ (norm_nonneg _) hJ

theorem graphResolvent_real_spectrum (J : D →L[ℂ] H) (M : D →L[ℂ] K)
    (hG : ∀ d e, inner ℂ d e=inner ℂ (J d) (J e)+inner ℂ (M d) (M e)) :
    spectrum ℝ (graphResolvent J) ⊆ Icc 0 1 := by
  intro r hr
  exact ⟨spectrum_nonneg_of_nonneg (graphResolvent_positive J).nonneg hr,
    (Real.le_norm_self r).trans ((spectrum.norm_le_norm_of_mem hr).trans
      (graphResolvent_norm_le J M hG))⟩

#print axioms graphResolvent_positive
#print axioms graphResolvent_real_spectrum
end
end SAQG.Release.ShiftedMassSelfAdjoint
