import Foundation.GapAnalysis

set_option autoImplicit false
namespace SAQG.Foundation.ContactAnalysis
open MeasureTheory Filter Set

theorem overlap_hasDerivAt_slip {b s₀ w : ℝ} (hb : 0 < b) (hw : 0 < w) (hs₀ : 0 ≤ s₀) :
    HasDerivAt (fun s => overlapIntegral b s w)
      (∫ t in Ioi (0:ℝ), -(slipFactor w t * weight b s₀ w t)) s₀ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let c : ℝ := (4*w^2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hf0 (t : ℝ) : 0 ≤ slipFactor w t :=
    div_nonneg (sub_nonneg.mpr (sech_le_one _)) (by positivity)
  have hfc (t : ℝ) : slipFactor w t ≤ c := by
    dsimp [slipFactor, c]
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith [sech_pos t]) (by positivity)
  let P : ℝ → ℝ → ℝ := fun s t => -(slipFactor w t * weight b s w t)
  have hp : Continuous (P s₀) := by
    have hsech : Continuous sech := Real.continuous_cosh.inv₀ (fun t => (Real.cosh_pos t).ne')
    have hslip : Continuous (slipFactor w) := (continuous_const.sub hsech).div_const _
    exact (hslip.mul (weight_continuous b s₀ w)).neg
  have hbI : Integrable (fun t : ℝ => (c * Real.exp c) * Real.exp (-b*t)) μ := by
    exact (exp_neg_integrableOn_Ioi 0 hb).const_mul _
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s => weight b s w) (F' := P)
    (s := Ioo (-1:ℝ) (s₀+1)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall (fun s => (weight_continuous b s w).aestronglyMeasurable))
    (weight_integrable hb hs₀) hp.aestronglyMeasurable _ hbI _).2
  · filter_upwards with t
    intro s hs
    have hexp : Real.exp (-(s * slipFactor w t)) ≤ Real.exp c := by
      apply Real.exp_le_exp.mpr
      calc
        -(s*slipFactor w t) = (-s)*slipFactor w t := by ring
        _ ≤ 1*slipFactor w t := mul_le_mul_of_nonneg_right (by linarith [hs.1]) (hf0 t)
        _ ≤ c := by rw [one_mul]; exact hfc t
    change ‖-(slipFactor w t * weight b s w t)‖ ≤ _
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg (hf0 t) (weight_pos b s w t).le)]
    have he : weight b s w t ≤ Real.exp (-b*t) * Real.exp c := by
      unfold weight
      have hse : Real.exp (-b*t)*sech t ≤ Real.exp (-b*t) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (sech_le_one _)
      exact mul_le_mul hse hexp (Real.exp_pos _).le (Real.exp_pos _).le
    calc
      _ ≤ c * (Real.exp (-b*t) * Real.exp c) :=
        mul_le_mul (hfc t) he (weight_pos b s w t).le hc.le
      _ = _ := by ring
  · filter_upwards with t
    intro s _
    have hlin : HasDerivAt (fun x : ℝ => -(x * slipFactor w t)) (-(slipFactor w t)) s := by
      convert (hasDerivAt_id s).mul_const (-(slipFactor w t)) using 1
      · funext x; simp [mul_neg]
      · simp
    convert hlin.exp.const_mul (Real.exp (-b*t) * sech t) using 1
    · rfl
    · unfold P weight; ring

theorem binding_hasDerivAt_slip_neg {lam b s₀ w : ℝ}
    (hl : 0 < lam) (hb : 0 < b) (hw : 0 < w) (hs₀ : 0 ≤ s₀) :
    ∃ g < 0, HasDerivAt (fun s => bindingKernel lam b s w) g s₀ := by
  let f := fun t => -(slipFactor w t * weight b s₀ w t)
  have hd := overlap_hasDerivAt_slip hb hw hs₀
  have hf : IntegrableOn f (Ioi 0) := by
    apply ((exp_neg_integrableOn_Ioi 0 hb).const_mul ((4*w^2)⁻¹)).mono'
    · have hc : Continuous (slipFactor w) :=
        (continuous_const.sub (Real.continuous_cosh.inv₀ (fun t => (Real.cosh_pos t).ne'))).div_const _
      exact (hc.mul (weight_continuous b s₀ w)).neg.aestronglyMeasurable
    · filter_upwards with t
      have hnn : 0 ≤ slipFactor w t :=
        div_nonneg (sub_nonneg.mpr (sech_le_one _)) (by positivity)
      have hle : slipFactor w t ≤ (4*w^2)⁻¹ := by
        unfold slipFactor
        rw [← one_div]
        exact div_le_div_of_nonneg_right (by linarith [sech_pos t]) (by positivity)
      change ‖-(slipFactor w t * weight b s₀ w t)‖ ≤ _
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hnn (weight_pos b s₀ w t).le)]
      have he : weight b s₀ w t ≤ Real.exp (-b*t) := by
        have hexp : Real.exp (-(s₀*slipFactor w t)) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hs₀ hnn))
        unfold weight
        calc
          _ ≤ (Real.exp (-b*t)*sech t)*1 := by
            exact mul_le_mul_of_nonneg_left hexp (mul_nonneg (Real.exp_pos _).le (sech_pos _).le)
          _ ≤ _ := by rw [mul_one]; exact mul_le_of_le_one_right (Real.exp_pos _).le (sech_le_one _)
      exact mul_le_mul hle he (weight_pos b s₀ w t).le (by positivity)
  have hi : (∫ t in Ioi (0:ℝ), f t) < 0 := by
    simpa using (strict_integral_of_pointwise hf (integrable_zero _ _ _)
      (fun t ht => neg_lt_zero.mpr (mul_pos (slipFactor_pos hw ht) (weight_pos b s₀ w t))))
  exact ⟨_, div_neg_of_neg_of_pos hi (mul_pos hl hb), hd.div_const _⟩

/-- Both physical partial derivatives are strictly negative at every
finite positive gap and every nonnegative squared slip, as claimed in
the sixth-edition manuscript §4.3. -/
theorem physicalGapKernel_both_partial_derivatives_neg {lam d s w : ℝ}
    (hl : 0 < lam) (hd : 0 < d) (hw : 0 < w) (hs : 0 ≤ s) :
    (∃ g < 0, HasDerivAt (fun e => physicalGapKernel lam e s w) g d) ∧
    (∃ g < 0, HasDerivAt (fun r => physicalGapKernel lam d r w) g s) := by
  refine ⟨binding_deriv_physical_gap_neg hl hd hs, ?_⟩
  exact binding_hasDerivAt_slip_neg hl (Real.sqrt_pos.2 (div_pos hd hl)) hw hs

end SAQG.Foundation.ContactAnalysis
