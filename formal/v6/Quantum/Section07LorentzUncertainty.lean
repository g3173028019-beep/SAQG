import Quantum.Section07MeasuredGround
import Mathlib.Tactic.Abel

/-! Original §7 independent bare-frame Lorentz test, cg:uncertain.
The Robertson bound is derived on a common domain in the bounded
operator model. This does not construct a normalized invariant state
of the noncompact Lorentz group. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
namespace SAQG.Quantum.Section07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def generatorVariance (G : E→ₗ[ℂ]E) (f : E) : ℝ :=
  ‖centeredObservable G (measuredExpectation G f) f‖^2

private theorem centered_mixed_commutator (A B : E→ₗ[ℂ]E) (a b : ℝ) :
    centeredObservable A a*centeredObservable B b-centeredObservable B b*centeredObservable A a=
      A*B-B*A := by
  ext f
  simp only [centeredObservable,LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply,
    LinearMap.id_apply,map_sub,map_smul,smul_sub,smul_smul]
  rw [mul_comm (a:ℂ) (b:ℂ)]
  abel

theorem original_lorentz_ROBERTSON (J D V : E→ₗ[ℂ]E)
    (hJ : J.IsSymmetric) (hD : D.IsSymmetric)
    (hComm : J*D-D*J=Complex.I • V) (f : E) :
    generatorVariance J f*generatorVariance D f≥
      |measuredExpectation V f|^2/4 := by
  let A := centeredObservable J (measuredExpectation J f)
  let B := centeredObservable D (measuredExpectation D f)
  have hA : A.IsSymmetric := centeredObservable_symmetric J hJ _
  have hB : B.IsSymmetric := centeredObservable_symmetric D hD _
  have hc : A*B-B*A=Complex.I • V := (centered_mixed_commutator J D _ _).trans hComm
  let z := ⟪A f,B f⟫_ℂ
  have hy : z-⟪B f,A f⟫_ℂ=Complex.I*⟪f,V f⟫_ℂ := by
    have h := congrArg (fun C : E→ₗ[ℂ]E=>⟪f,C f⟫_ℂ) hc
    change ⟪f,(A*B-B*A) f⟫_ℂ=⟪f,(Complex.I • V) f⟫_ℂ at h
    rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,inner_sub_right,
      ←hA f (B f),←hB f (A f),LinearMap.smul_apply,inner_smul_right] at h
    exact h
  have him : 2*z.im=measuredExpectation V f := by
    have h := congrArg Complex.im hy
    have he : (⟪B f,A f⟫_ℂ).im= -z.im :=
      inner_im_symm (𝕜:=ℂ) (B f) (A f)
    simp only [Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
      zero_add] at h
    rw [he] at h
    unfold measuredExpectation
    linarith only [h]
  have h : |measuredExpectation V f|/2≤‖A f‖*‖B f‖ := by
    rw [←him,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),mul_comm 2,
      mul_div_cancel_right₀ _ (by norm_num : (2:ℝ)≠0)]
    exact (Complex.abs_im_le_norm z).trans (norm_inner_le_norm _ _)
  have hs := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (by norm_num)) h 2
  change ‖A f‖^2*‖B f‖^2≥_
  rw [div_pow,mul_pow] at hs
  norm_num at hs
  simpa only [sq_abs] using hs

theorem original_common_rotation_singlet_has_zero_relative_mean
    (J D V : E→ₗ[ℂ]E) (hJ : J.IsSymmetric) (hD : D.IsSymmetric)
    (hComm : J*D-D*J=Complex.I • V) (f : E) (hSinglet : J f=0) :
    measuredExpectation V f=0 := by
  have h := original_lorentz_ROBERTSON J D V hJ hD hComm f
  have hZ : generatorVariance J f=0 := by
    have hz : measuredExpectation J f=0 := by simp [measuredExpectation,hSinglet]
    simp [generatorVariance,centeredObservable,hz,hSinglet]
  rw [hZ,zero_mul,sq_abs] at h
  nlinarith only [h,sq_nonneg (measuredExpectation V f)]

theorem original_relative_mean_forces_variance
    (J D V : E→ₗ[ℂ]E) (hJ : J.IsSymmetric) (hD : D.IsSymmetric)
    (hComm : J*D-D*J=Complex.I • V) (f : E) :
    |measuredExpectation V f|/2≤generatorVariance J f ∨
      |measuredExpectation V f|/2≤generatorVariance D f := by
  by_contra! h
  have hD0 : 0≤generatorVariance D f := sq_nonneg _
  have hΔ : 0 < |measuredExpectation V f|/2 := hD0.trans_lt h.2
  have hProd : generatorVariance J f*generatorVariance D f<
      (|measuredExpectation V f|/2)*(|measuredExpectation V f|/2) :=
    (mul_le_mul_of_nonneg_right h.1.le hD0).trans_lt (mul_lt_mul_of_pos_left h.2 hΔ)
  have hh := original_lorentz_ROBERTSON J D V hJ hD hComm f
  nlinarith only [hProd,hh]

#print axioms original_lorentz_ROBERTSON
#print axioms original_common_rotation_singlet_has_zero_relative_mean
#print axioms original_relative_mean_forces_variance
end SAQG.Quantum.Section07
