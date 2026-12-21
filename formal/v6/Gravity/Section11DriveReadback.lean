import Gravity.Section11ContactIdentifiability

/-! Original all-real source observation, ll.3306–3318, using the same
physical normalizations j,ρc,ℏ; verifies frequency surjectivity and
relates the measured ordinary point values to the exact distributional
inversion. Z represents the tempered measured Fourier output; no
pointwise pairing with a tempered distribution having no such
representative is presumed. -/
open MeasureTheory FourierTransform
open scoped FourierTransform TemperedDistribution SchwartzMap
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
noncomputable section

theorem original_all_real_drive_quadratic_ratio_forces_constant_weight
    (ħ ρ : ℝ) (hħ : 0<ħ) (hρ : 0<ρ)
    (W : 𝓢'(ℝ,ℂ)) (Z : ℝ→ℂ) (Zt : Z.HasTemperateGrowth)
    (Z0 : Z 0 ≠ 0)
    (rep : 𝓕 (TemperedDistribution.smulLeftCLM ℂ (contactChirp (-(ρ/(2*ħ)))) W) =
      Zt.toTemperedDistribution volume)
    (read : ∀ j : ℝ, Z (-j/(2*Real.pi*ħ)) / Z 0 =
      Complex.exp (((j^2/(2*ħ*ρ):ℝ):ℂ) * Complex.I)) :
    W = (Z 0/contactFourierConstant (ρ/(2*ħ))) • contactChirpDistribution 0 := by
  have positive : 0<ρ/(2*ħ) := by positivity
  apply original_contact_total_drive_identifies_constant_tempered_weight _ positive
  rw [rep]
  have point (k : ℝ) : Z k = Z 0*contactChirp (Real.pi^2/(ρ/(2*ħ))) k := by
    let j := -(2*Real.pi*ħ)*k
    have jE : -j/(2*Real.pi*ħ) = k := by
      unfold j
      field_simp [Real.pi_ne_zero,hħ.ne']
    have S := read j
    rw [← original_contact_real_drive_frequency_is_exact ħ ρ j hħ hρ,jE] at S
    exact ((div_eq_iff Z0).1 S).trans (mul_comm _ _)
  ext g
  change (∫ k : ℝ, g k * Z k) =
    Z 0 * (∫ k : ℝ, g k * contactChirp (Real.pi^2/(ρ/(2*ħ))) k)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  rw [point]
  ring

theorem original_any_nonzero_metric_factor_cancels_in_contact_ratio
    (Z : ℝ→ℂ) (w : ℂ) (hw : w≠0) (j : ℝ) :
    (w*Z j)/(w*Z 0) = Z j/Z 0 :=
  mul_div_mul_left _ _ hw

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.original_all_real_drive_quadratic_ratio_forces_constant_weight
#print axioms SAQG.Sections.Gravity.Section11.original_any_nonzero_metric_factor_cancels_in_contact_ratio
