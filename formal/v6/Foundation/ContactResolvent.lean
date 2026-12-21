import Foundation.SpectralRoot
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Domain-sensitive rank-one spectral identification

Use a *separate* operator domain and its linear embedding. The
Birman–Schwinger equivalence does not assume the unbounded operator
is an everywhere-defined algebra element. The remaining analytic
obligation is to construct the exact dilation resolvent and identify
its matrix element with the continuum kernel.
-/

set_option autoImplicit false
namespace SAQG.Foundation.ContactAnalysis

universe u v w

section Algebra
variable {K : Type u} [Field K] {E : Type v} {D : Type w} [AddCommGroup E] [Module K E]
    [AddCommGroup D] [Module K D]

/-- `R` is the shifted operator on its domain, not the inverse map.
The candidate eigenvector is R⁻¹Ω in the domain. -/
def resolventOverlap (R : D ≃ₗ[K] E) (ι : D →ₗ[K] E) (p : E →ₗ[K] K) (Ω : E) : K :=
  p (ι (R.symm Ω))

theorem rankOne_eigen_iff_spectral (R : D ≃ₗ[K] E) (ι : D →ₗ[K] E)
    (p : E →ₗ[K] K) (Ω : E) (J : K) (hΩ : Ω ≠ 0) :
    (∃ ψ : D, ψ ≠ 0 ∧ R ψ = (J*p (ι ψ)) • Ω) ↔ 1 = J*resolventOverlap R ι p Ω := by
  constructor
  · rintro ⟨ψ,hψ,h⟩
    have hrep : ψ = (J*p (ι ψ)) • R.symm Ω := by
      have := congrArg R.symm h
      simpa using this
    have hα : p (ι ψ) ≠ 0 := by
      intro h0
      simp [h0] at hrep
      exact hψ hrep
    have hscalar := congrArg (fun d => p (ι d)) hrep
    simp only [map_smul, smul_eq_mul] at hscalar
    apply mul_right_cancel₀ hα
    rw [one_mul]
    unfold resolventOverlap
    linear_combination hscalar
  · intro h
    refine ⟨R.symm Ω, ?_, ?_⟩
    · intro hz
      have := congrArg R hz
      exact hΩ (by simpa using this)
    · rw [R.apply_symm_apply]
      change Ω = (J*resolventOverlap R ι p Ω) • Ω
      rw [← h, one_smul]

theorem rankOne_eigenvector_line (R : D ≃ₗ[K] E) (ι : D →ₗ[K] E)
    (p : E →ₗ[K] K) (Ω : E) (J : K) (ψ : D)
    (h : R ψ = (J*p (ι ψ)) • Ω) :
    ψ = (J*p (ι ψ)) • R.symm Ω := by
  have := congrArg R.symm h
  simpa using this

end Algebra

section PhysicalBridge
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Type v} [AddCommGroup D] [Module ℂ D]

/-- Once the exact Hilbert resolvent is supplied, the scalar root is
equivalent to a nonzero genuine domain eigenvector. Normalization of
Ω makes the rank-one term an orthogonal projector; nonzero suffices
for this spectral equivalence. -/
theorem hilbert_eigen_from_kernel_identity
    (R : D ≃ₗ[ℂ] E) (ι : D →ₗ[ℂ] E) (Ω : E)
    (lam d s w J : ℝ) (hΩ : Ω ≠ 0)
    (hkernel : inner ℂ Ω (ι (R.symm Ω)) = (physicalGapKernel lam d s w : ℂ)) :
    (∃ ψ : D, ψ ≠ 0 ∧ R ψ = (J : ℂ) • (InnerProductSpace.rankOne ℂ Ω Ω (ι ψ))) ↔
      1 = J*physicalGapKernel lam d s w := by
  let p : E →ₗ[ℂ] ℂ := (innerSL ℂ Ω).toLinearMap
  have hr := rankOne_eigen_iff_spectral R ι p Ω (J : ℂ) hΩ
  have hK : resolventOverlap R ι p Ω = (physicalGapKernel lam d s w : ℂ) := hkernel
  rw [hK] at hr
  convert hr using 1
  · simp only [InnerProductSpace.rankOne_apply, smul_smul]
    rfl
  · norm_cast

end PhysicalBridge

end SAQG.Foundation.ContactAnalysis
