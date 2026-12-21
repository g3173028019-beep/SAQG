import Dynamics.Section16PoleMeasure
import Dynamics.Section16FeynmanMoments
import Dynamics.GuideAbsoluteTest
import Dynamics.Moments

/-! Exact negative moments of the genuine §16 oscillator measure
follow from the positive change of variables, independently of
differentiation under a cut. This supplies the true bounded Taylor
remainder for the response on the measured positive measure. -/
namespace SAQG.Full.Dynamics.Section16SpectralMoments
open MeasureTheory Set Filter
open Section16PoleMeasure Section16FeynmanMoments
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1150000
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem exact_oscillator_inverse_moments (δ : ℝ) (n : ℕ) (hd : 0<δ)
    (hg : ∀ᵐ y ∂ν, δ≤y) :
    (positivePoleMeasure ν δ hd hg).inverseMoment n =
      inverseGuideMoment ν (n+1) 0*
        (∫ u, parameterFraction u^n ∂parameterMeasure) := by
  let P := positivePoleMeasure ν δ hd hg
  let G := fun s : ℝ=>(s⁻¹)^n
  let Y := fun y : ℝ=>(y⁻¹)^(n+1)
  let U := fun u : ℝ=>parameterFraction u^n
  let F := fun q : ℝ×ℝ=>ENNReal.ofReal (G (poleFrequency q))
  have hG : Measurable G := by unfold G; fun_prop
  have hY : Measurable Y := by unfold Y; fun_prop
  have hU : Measurable U := by unfold U parameterFraction; fun_prop
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (hG.comp poleFrequency_measurable)
  have hY₀ : 0≤ᵐ[ν] Y := hg.mono (fun y hy=>pow_nonneg (inv_nonneg.2 (hd.le.trans hy)) _)
  have hU₀ : 0≤ᵐ[parameterMeasure] U := parameter_fraction_ae_bounds.mono (fun u hu=>pow_nonneg hu.1 _)
  have hG₀ : 0≤ᵐ[P.mu] G := P.gap.mono (fun s hs=>pow_nonneg (inv_nonneg.2 (P.gap_pos.le.trans hs)) _)
  have hYI : Integrable Y ν := by
    refine (integrable_const ((δ⁻¹)^(n+1) : ℝ)).mono' hY.aestronglyMeasurable ?_
    filter_upwards [hg] with y hy
    change ‖(y⁻¹)^(n+1)‖≤(δ⁻¹)^(n+1)
    rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.2 (hd.le.trans hy)) _)]
    exact pow_le_pow_left₀ (inv_nonneg.2 (hd.le.trans hy)) (inv_anti₀ hd hy) _
  have hUI : Integrable U parameterMeasure := parameter_fraction_integrable n
  have H : (∫⁻ s, ENNReal.ofReal (G s) ∂P.mu) =
      (∫⁻ y, ENNReal.ofReal (Y y) ∂ν)*(∫⁻ u, ENNReal.ofReal (U u) ∂parameterMeasure) := by
    change (∫⁻ s, ENNReal.ofReal (G s) ∂poleMeasure ν δ)=_
    let _ : IsFiniteMeasure (weightedGap ν δ) := weightedGap_finite ν δ hd
    have hGM : Measurable (fun s=>ENNReal.ofReal (G s)) := ENNReal.measurable_ofReal.comp hG
    have hUM : Measurable (fun u=>ENNReal.ofReal (U u)) := ENNReal.measurable_ofReal.comp hU
    have hYM : Measurable (fun y=>ENNReal.ofReal (Y y)) := ENNReal.measurable_ofReal.comp hY
    rw [poleMeasure,lintegral_map hGM poleFrequency_measurable]
    change (∫⁻ q, F q ∂(weightedGap ν δ).prod parameterMeasure)=_
    rw [lintegral_prod F hF.aemeasurable,weightedGap,
      lintegral_withDensity_eq_lintegral_mul _ (inverseDensity_measurable δ) hF.lintegral_prod_right',
      ← lintegral_mul_const _ hYM]
    apply lintegral_congr_ae
    filter_upwards [hg] with y hy
    have hYP : 0<y := hd.trans_le hy
    change inverseDensity δ y*(∫⁻ u, F (y,u) ∂parameterMeasure)=_
    have hFy : Measurable (fun u : ℝ=>F (y,u)) := hF.comp measurable_prodMk_left
    rw [← lintegral_const_mul _ hFy,← lintegral_const_mul _ hUM]
    apply lintegral_congr_ae
    filter_upwards [parameter_fraction_ae_bounds] with u hu
    simp only [inverseDensity,max_eq_right hy,F,G,Y,U,poleFrequency]
    have Hpow : ((y/parameterFraction u)⁻¹)^n = (y⁻¹)^n*(parameterFraction u)^n := by
      rw [inv_div,div_eq_mul_inv,mul_pow]
      exact mul_comm _ _
    rw [Hpow,← ENNReal.ofReal_mul (inv_nonneg.2 hYP.le),
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hYP.le) _),pow_succ (y⁻¹) n]
    congr 1
    ring
  change (∫ s, G s ∂P.mu)=_
  rw [integral_eq_lintegral_of_nonneg_ae hG₀ hG.aestronglyMeasurable,H,
    ← ofReal_integral_eq_lintegral_ofReal hYI hY₀,
    ← ofReal_integral_eq_lintegral_ofReal hUI hU₀,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hY₀),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hU₀)]
  simp only [inverseGuideMoment,zero_add,Y,U]

theorem exact_oscillator_low_order_expansion (δ z : ℝ) (hd : 0<δ) (hz : 0≤z)
    (hg : ∀ᵐ y ∂ν, δ≤y) :
    let P := positivePoleMeasure ν δ hd hg
    let R := z^3*(∫ s, ((s^2)*(s+z))⁻¹ ∂P.mu)
    P.response z =
      P.mass-z*(inverseGuideMoment ν 2 0/6)+z^2*(inverseGuideMoment ν 3 0/30)-R ∧
      0≤R ∧ R≤z^3*P.inverseMoment 3 := by
  intro P R
  have h₁ := exact_oscillator_inverse_moments ν δ 1 hd hg
  have h₂ := exact_oscillator_inverse_moments ν δ 2 hd hg
  simp only [pow_one,parameter_fraction_first] at h₁
  rw [parameter_fraction_second] at h₂
  have H := shear_response_remainder P z hz
  change P.response z=P.mass-z*P.inverseMoment 1+z^2*P.inverseMoment 2-R ∧ _ at H
  change P.inverseMoment 1=_ at h₁
  change P.inverseMoment 2=_ at h₂
  rw [h₁,h₂] at H
  refine ⟨H.1.trans ?_,H.2⟩
  ring

#print axioms exact_oscillator_inverse_moments
#print axioms exact_oscillator_low_order_expansion
end
end SAQG.Full.Dynamics.Section16SpectralMoments
