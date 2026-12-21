import Release.Section33ActualComplexNormalization
import Mathlib.Probability.Distributions.Cauchy

/-! Moving-energy Poisson readback on the lower half-plane, for the
imaginary boundary needed by the original signed contour. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Set Filter MeasureTheory Complex ProbabilityTheory
open scoped Topology
namespace SAQG.Release.Section33
open SAQG.Release.LogDispersion

private theorem lorentz_mass : (∫ t : ℝ,(1+t^2)⁻¹)=Real.pi := by
  have H := integral_cauchyPDFReal_eq_one 0 (γ := 1) (by norm_num)
  simp only [cauchyPDFReal,NNReal.coe_one,mul_one,sub_zero,one_pow,integral_const_mul] at H
  simpa only [add_comm (1 : ℝ)] using
    ((inv_mul_eq_iff_eq_mul₀ Real.pi_ne_zero).mp H |>.trans (mul_one _))

private theorem lorentz_integrable : Integrable (fun t : ℝ=>(1+t^2)⁻¹) :=
  Integrable.of_integral_ne_zero (by rw [lorentz_mass]; exact Real.pi_ne_zero)

theorem signed_poisson_complex_exact (f : ℝ→ℝ) (hf : Measurable f)
    (hi : Integrable (fun y : ℝ=>f y/(1+|y|))) (z : ℂ) (hz : z∈Lower) :
    (signedComplexResolvent volume f z).im =
      ∫ t : ℝ,f (-z.re+(-z.im)*t)*(1+t^2)⁻¹ := by
  have hpos : 0< -z.im := neg_pos.mpr hz
  have E (y : ℝ) : (y:ℂ)+z=Boundary.denominator (-z.re) (-z.im) y := by
    apply Complex.ext <;> simp [Boundary.denominator,Complex.mul_im,Complex.mul_re]
  unfold signedComplexResolvent
  simp_rw [E]
  have I := Boundary.resolvent_integrable f (-z.re) (-z.im) hpos hf hi
  have H := Complex.imCLM.integral_comp_comm I
  simp only [Complex.imCLM_apply] at H
  rw [←H,←Boundary.poisson_scale f (-z.re) (-z.im) hpos]
  refine integral_congr_ae (ae_of_all _ fun y=>?_ )
  simp [Boundary.denominator,Boundary.poisson,div_eq_mul_inv,
    Complex.mul_im,Complex.mul_re,Complex.inv_im,Complex.normSq_apply,pow_two]

theorem signed_poisson_joint_boundary (f : ℝ→ℝ) (B s : ℝ) (hf : Measurable f)
    (hB : ∀ y, |f y|≤B) (hc : ContinuousAt f s)
    (hi : Integrable (fun y : ℝ=>f y/(1+|y|))) :
    Tendsto (fun z=>(signedComplexResolvent volume f z).im) (𝓝[Lower] (-(s:ℂ)))
      (𝓝 (Real.pi*f s)) := by
  let l := 𝓝[Lower] (-(s:ℂ))
  let H (z : ℂ) (t : ℝ) := f (-z.re+(-z.im)*t)*(1+t^2)⁻¹
  have D : Tendsto (fun z=>∫ t : ℝ,H z t) l (𝓝 (∫ t : ℝ,f s*(1+t^2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ=>B*(1+t^2)⁻¹)
      (.of_forall fun z => ((hf.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable)
      ?_ (lorentz_integrable.const_mul B) ?_
    · exact .of_forall fun z=>ae_of_all _ fun t=>by
        change ‖f (-z.re+(-z.im)*t)*(1+t^2)⁻¹‖≤_
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(1+t^2)⁻¹)]
        exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
    · exact ae_of_all _ fun t => by
        have T : Tendsto (fun z : ℂ=> -z.re+(-z.im)*t) l (𝓝 s) := by
          have C : Continuous (fun z : ℂ=> -z.re+(-z.im)*t) := by fun_prop
          simpa [l] using (C.tendsto (-(s:ℂ))).mono_left
            (nhdsWithin_le_nhds (s := Lower))
        exact (hc.tendsto.comp T).mul_const _
  rw [integral_const_mul,lorentz_mass,mul_comm] at D
  refine D.congr' ?_
  filter_upwards [show ∀ᶠ z in l,z∈Lower from self_mem_nhdsWithin] with z hz
  exact (signed_poisson_complex_exact f hf hi z hz).symm

theorem signed_poisson_im_uniform_bound (f : ℝ→ℝ) (B : ℝ) (hf : Measurable f)
    (hB : ∀ y, |f y|≤B) (hi : Integrable (fun y : ℝ=>f y/(1+|y|)))
    (z : ℂ) (hz : z∈Lower) :
    |(signedComplexResolvent volume f z).im|≤Real.pi*B := by
  rw [signed_poisson_complex_exact f hf hi z hz,←Real.norm_eq_abs]
  have I := lorentz_integrable.const_mul B
  have H : ‖∫ t : ℝ,f (-z.re+(-z.im)*t)*(1+t^2)⁻¹‖≤∫ t : ℝ,B*(1+t^2)⁻¹ := by
    apply norm_integral_le_of_norm_le I
    exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(1+t^2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
  rwa [integral_const_mul,lorentz_mass,mul_comm] at H

#print axioms signed_poisson_complex_exact
#print axioms signed_poisson_joint_boundary
#print axioms signed_poisson_im_uniform_bound
end SAQG.Release.Section33
