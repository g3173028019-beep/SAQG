import Quantum.Section07StaticSusceptibility
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Complex.Basic

/-! The susceptibility transition premise is the support of the
measured centered lever in the actual spectral frame of H-E₀.
It implies the required tangent form inequality term by term,
without requiring a cap on dark transitions. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Topology BigOperators
open Filter InnerProductSpace
namespace SAQG.Quantum.Section07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

theorem original_actual_spectral_transition_form
    (A : E →L[ℂ] E) (hA : A.toLinearMap.IsSymmetric) (u v : E)
    (hAction : A v=u) (Λ : ℝ)
    (hPositive : ∀ i, 0≤hA.eigenvalues rfl i)
    (hCut : ∀ i, (hA.eigenvectorBasis rfl).repr u i ≠ 0 → hA.eigenvalues rfl i ≤ Λ) :
    ‖A v‖^2≤Λ*measuredExpectation A.toLinearMap v := by
  let b := hA.eigenvectorBasis rfl
  let gap := hA.eigenvalues rfl
  let z i := b.repr v i
  have hc i : b.repr (A v) i = (gap i:ℂ)*z i :=
    hA.eigenvectorBasis_apply_self_apply rfl v i
  have hnorm : ‖A v‖^2=∑ i,(gap i)^2*‖z i‖^2 := by
    rw [←b.repr.norm_map (A v),EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl (fun i _=>?_ )
    rw [hc,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hE : measuredExpectation A.toLinearMap v = ∑ i,gap i*‖z i‖^2 := by
    change (⟪v,A v⟫_ℂ).re=_
    rw [←b.repr.inner_map_map,PiLp.inner_apply]
    change Complex.reCLM (∑ i,⟪b.repr v i,b.repr (A v) i⟫_ℂ)=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc]
    change (⟪z i,(gap i:ℂ) • z i⟫_ℂ).re=_
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K (𝕜:=ℂ)]
    change ((gap i:ℂ)*((‖z i‖:ℝ):ℂ)^2).re=_
    simp [pow_two,Complex.mul_re,Complex.mul_im]
  rw [hnorm,hE,Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _=>?_ )
  by_cases h : b.repr u i = 0
  · have hzero : ((gap i:ℝ):ℂ)*z i=0 := by rw [←hc,hAction,h]
    rcases mul_eq_zero.mp hzero with hi | hi
    · have hgap0 : gap i=0 := Complex.ofReal_eq_zero.mp hi
      simp [hgap0]
    · simp [hi]
  · have hi : gap i≤Λ := hCut i h
    have h0 : 0≤gap i := hPositive i
    have hi' : (gap i)^2≤Λ*gap i := by nlinarith only [mul_le_mul_of_nonneg_right hi h0]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hi' (sq_nonneg ‖z i‖)

theorem original_actual_finite_static_susceptibility
    (A G : E →L[ℂ] E) (hA : A.toLinearMap.IsSymmetric) (hG : G.toLinearMap.IsSymmetric)
    (Ω v : E) (hΩ : ‖Ω‖=1) (hGround : A Ω=0)
    (ψ : ℝ→E) (e : ℝ→ℝ) (e' Λ : ℝ) (hΛ : 0<Λ)
    (hψ0 : ψ 0=Ω) (he0 : e 0=0)
    (hψ : HasDerivAt ψ v 0) (he : HasDerivAt e e' 0)
    (hn : ∀ᶠ j in 𝓝 (0:ℝ), ‖ψ j‖=1)
    (hEigen : ∀ᶠ j in 𝓝 (0:ℝ), A (ψ j)-j • G (ψ j)=e j • ψ j)
    (hPositive : ∀ i, 0≤hA.eigenvalues rfl i)
    (hCut : ∀ i, (hA.eigenvectorBasis rfl).repr
        (centeredObservable G.toLinearMap (measuredExpectation G.toLinearMap Ω) Ω) i≠0 →
      hA.eigenvalues rfl i≤Λ) :
    2*generatorVariance G.toLinearMap Ω/Λ≤deriv (fun j=>measuredExpectation G.toLinearMap (ψ j)) 0 := by
  have hV := (original_affine_force_response A G hA hG Ω v hΩ hGround ψ e e'
    hψ0 he0 hψ he hn hEigen).1
  exact original_static_susceptibility_lower A G hA hG Ω v hΩ hGround ψ e e' Λ hΛ
    hψ0 he0 hψ he hn hEigen
    (original_actual_spectral_transition_form A hA _ v hV Λ hPositive hCut)

#print axioms original_actual_spectral_transition_form
#print axioms original_actual_finite_static_susceptibility
end SAQG.Quantum.Section07
