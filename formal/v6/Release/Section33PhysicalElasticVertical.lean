import Release.Section33ElasticHighPVHolder
import Release.Section33SignedRealControl
import Release.Section33SignedAnalyticContour

/-! An integrable symmetric subtraction is enough for the actual
vertical elastic lip. Unlike a slope assumption, the already checked
quantitative half-Hölder model supplies this integrability. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
open Set Filter MeasureTheory Complex
open scoped Topology
namespace SAQG.Release.Section33
open SAQG.Release.LogDispersion SAQG.Release.PrincipalValue

theorem signed_vertical_from_integrable_pv_remainder (w : ℝ→ℝ) (s r B : ℝ)
    (hm : Measurable w) (hw : Integrable w) (hb : ∀ y,|w y|≤B) (hc : ContinuousAt w s)
    (hR : Integrable (remainder w s r)) :
    Tendsto (fun ε : ℝ=>signedComplexResolvent volume w (Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ)) (𝓝 ((principalValue w s r:ℂ)+((Real.pi*w s:ℝ):ℂ)*I)) := by
  let z := fun ε : ℝ=>Boundary.denominator s ε 0
  have epos : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),0<ε := self_mem_nhdsWithin
  have wf : Integrable (fun y : ℝ=>w y/(1+|y|)) := hw.abs.mono'
    (hm.div (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y=>by
      simp only [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0≤1+|y|)]
      exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg y)))
  have J : Tendsto z (𝓝[>] (0:ℝ)) (𝓝[Lower] (-(s:ℂ))) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · have C : ContinuousAt z (0:ℝ) := by unfold z Boundary.denominator; fun_prop
      have Z : z 0= -(s:ℂ) := by simp [z,Boundary.denominator]
      rw [←Z]
      exact C.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [epos] with e he
      simp [z,Boundary.denominator,Complex.mul_im,he]
  have Im := (signed_poisson_joint_boundary w B s hm hb hc wf).comp J
  let G := fun (e y : ℝ)=>remainder w s r y * ((y-s)^2/((y-s)^2+e^2))
  have D : Tendsto (fun e=>∫ y : ℝ,G e y) (𝓝[>] (0:ℝ))
      (𝓝 (∫ y : ℝ,remainder w s r y)) := by
    have rm : Measurable (remainder w s r) := by
      unfold remainder constantCore
      exact (hm.sub (measurable_const.indicator (measurableSet_lt (by fun_prop) measurable_const))).div
        (by fun_prop)
    refine tendsto_integral_filter_of_dominated_convergence (fun y : ℝ=>‖remainder w s r y‖)
      (.of_forall fun e=>(rm.mul (by fun_prop)).aestronglyMeasurable) ?_ hR.norm ?_
    · exact .of_forall fun e=>ae_of_all _ fun y=>by
        change ‖remainder w s r y*((y-s)^2/((y-s)^2+e^2))‖≤‖remainder w s r y‖
        rw [norm_mul,Real.norm_of_nonneg (by positivity : 0≤(y-s)^2/((y-s)^2+e^2))]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
    · refine (show ∀ᵐ y : ℝ ∂volume,y≠s from by simp [ae_iff]).mono (fun y hy=>?_ )
      have N : (y-s)^2≠0 := pow_ne_zero 2 (sub_ne_zero.mpr hy)
      have CZ : ContinuousAt (fun e : ℝ=>(y-s)^2/((y-s)^2+e^2)) 0 := by
        fun_prop (disch := simpa only [zero_pow (by decide : (2:ℕ)≠0),add_zero] using N)
      have H := (CZ.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).const_mul (remainder w s r y)
      simpa only [G,zero_pow (by decide : (2:ℕ)≠0),add_zero,div_self N,mul_one] using H
  have R : Tendsto (fun e=>(signedComplexResolvent volume w (z e)).re)
      (𝓝[>] (0:ℝ)) (𝓝 (principalValue w s r)) := by
    refine D.congr' ?_
    filter_upwards [epos] with e he
    have h : z e∈Lower := by simp [z,Boundary.denominator,Complex.mul_im,he]
    rw [signed_real_regularized_exact w hm r wf (z e) h]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      have E1 : (z e).re= -s := by simp [z,Boundary.denominator,Complex.mul_re]
      have E2 : (z e).im= -e := by simp [z,Boundary.denominator,Complex.mul_im]
      change remainder w s r y*((y-s)^2/((y-s)^2+e^2)) =
        (w y-constantCore (-(z e).re) r (w (-(z e).re)) y)*realKernel (-(z e).re) (-(z e).im) y
      simp only [E1,E2,neg_neg,remainder,realKernel]
      by_cases Y : y-s=0
      · simp [Y]
      · field_simp [Y]
  refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp R).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp Im).mul_const I)).congr (fun e=>?_ )
  exact Complex.re_add_im _

#print axioms signed_vertical_from_integrable_pv_remainder
end SAQG.Release.Section33
