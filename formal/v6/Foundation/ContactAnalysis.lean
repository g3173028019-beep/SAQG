import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic
import Foundation.Microgeometry

/-!
# Rank-one binding kernel in the actual continuum

Sixth edition, section "A force holding two embeddings together",
lines 736–779. Proves analytic strict monotonicity of the manuscript's
improper integral, not of a quadrature or finite effective model.
Existence of a gap and the Birman–Schwinger equation are separate
spectral hypotheses; the gap comparison is proved conditional on them.
-/

set_option autoImplicit false
namespace SAQG.Foundation.ContactAnalysis
open MeasureTheory Filter Set

noncomputable def sech (t : ℝ) : ℝ := (Real.cosh t)⁻¹
theorem sech_pos (t : ℝ) : 0 < sech t := inv_pos.mpr (Real.cosh_pos _)
theorem sech_lt_one {t : ℝ} (ht : 0 < t) : sech t < 1 := by
  have h := Real.one_lt_cosh.mpr ht.ne'
  simpa [sech, one_div] using
    (one_div_lt_one_div_of_lt zero_lt_one h : 1 / Real.cosh t < 1 / 1)

theorem sech_le_one (t : ℝ) : sech t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [sech]
  · have h := Real.one_lt_cosh.mpr ht
    exact le_of_lt (by simpa [sech, one_div] using
      (one_div_lt_one_div_of_lt zero_lt_one h : 1 / Real.cosh t < 1 / 1))

noncomputable def slipFactor (w t : ℝ) : ℝ := (1-sech t)/(4*w^2)
noncomputable def weight (b s w t : ℝ) : ℝ :=
  Real.exp (-b*t) * sech t * Real.exp (-(s * slipFactor w t))

theorem slipFactor_pos {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    0 < slipFactor w t := by
  unfold slipFactor
  have h := sech_lt_one ht
  positivity

theorem weight_pos (b s w t : ℝ) : 0 < weight b s w t :=
  mul_pos (mul_pos (Real.exp_pos _) (sech_pos _)) (Real.exp_pos _)

theorem weight_continuous (b s w : ℝ) : Continuous (weight b s w) := by
  have hsech : Continuous sech := Real.continuous_cosh.inv₀ (fun t => (Real.cosh_pos t).ne')
  have hslip : Continuous (slipFactor w) := (continuous_const.sub hsech).div_const _
  unfold weight
  exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hsech).mul
    (Real.continuous_exp.comp ((continuous_const.mul hslip).neg)))

theorem weight_integrable {b s w : ℝ} (hb : 0 < b) (hs : 0 ≤ s) :
    IntegrableOn (weight b s w) (Ioi 0) := by
  apply (exp_neg_integrableOn_Ioi 0 hb).mono'
  · exact (weight_continuous b s w).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_pos (weight_pos b s w t)]
    have hsf : 0 ≤ slipFactor w t := by
      unfold slipFactor
      apply div_nonneg (sub_nonneg.mpr (sech_le_one _))
      positivity
    have hx : Real.exp (-(s*slipFactor w t)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hs hsf))
    calc
      _ ≤ (Real.exp (-b*t)*sech t)*1 := by exact mul_le_mul_of_nonneg_left hx (mul_nonneg (Real.exp_pos _).le (sech_pos _).le)
      _ ≤ _ := by rw [mul_one]; exact mul_le_of_le_one_right (Real.exp_pos _).le (sech_le_one _)

noncomputable def overlapIntegral (b s w : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), weight b s w t

/-- Measured positive branches, no conditional “assume the integral decreases.” -/
theorem strict_integral_of_pointwise {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (h : ∀ t, 0 < t → f t < g t) :
    (∫ t in Ioi (0:ℝ), f t) < ∫ t in Ioi (0:ℝ), g t := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  change (∫ t, f t ∂μ) < ∫ t, g t ∂μ
  have hmem : ∀ᵐ t ∂μ, t ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  have hle : 0 ≤ᵐ[μ] fun t => g t - f t := by
    filter_upwards [hmem] with t ht
    exact (sub_pos.mpr (h t ht)).le
  have hsup : Ioo (0:ℝ) 1 ⊆ Function.support (fun t => g t - f t) := by
    intro t ht
    exact (sub_pos.mpr (h t ht.1)).ne'
  have hp0 : 0 < μ (Ioo 0 1) := by
    dsimp [μ]
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1),
      Real.volume_Ioo]
    norm_num
  have hp : 0 < ∫ t, (g t-f t) ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hle (hg.sub hf)).2
      (lt_of_lt_of_le hp0 (measure_mono hsup))
  rw [integral_sub hg hf] at hp
  exact sub_pos.mp hp

theorem overlap_pos {b s w : ℝ} (hb : 0 < b) (hs : 0 ≤ s) : 0 < overlapIntegral b s w := by
  unfold overlapIntegral
  simpa using (strict_integral_of_pointwise (f := fun _ => 0) (g := weight b s w)
    (integrable_zero _ _ _) (weight_integrable hb hs) (fun t _ => weight_pos b s w t))

theorem overlap_strict_slip {b s s' w : ℝ} (hb : 0 < b) (hw : 0 < w)
    (hs : 0 ≤ s) (hss : s < s') :
    overlapIntegral b s' w < overlapIntegral b s w := by
  apply strict_integral_of_pointwise (weight_integrable hb (hs.trans hss.le))
    (weight_integrable hb hs)
  intro t ht
  unfold weight
  apply mul_lt_mul_of_pos_left _ (mul_pos (Real.exp_pos _) (sech_pos t))
  apply Real.exp_lt_exp.mpr
  exact neg_lt_neg (mul_lt_mul_of_pos_right hss (slipFactor_pos hw ht))

theorem overlap_strict_gap {b b' s w : ℝ} (hb : 0 < b) (hbb : b < b') (hs : 0 ≤ s) :
    overlapIntegral b' s w < overlapIntegral b s w := by
  apply strict_integral_of_pointwise (weight_integrable (hb.trans hbb) hs)
    (weight_integrable hb hs)
  intro t ht
  unfold weight
  apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
  apply mul_lt_mul_of_pos_right _ (sech_pos _)
  apply Real.exp_lt_exp.mpr
  simp only [neg_mul]
  exact neg_lt_neg (mul_lt_mul_of_pos_right hbb ht)

/-- b=√(δ/λ), positive branch. The common factor 1/(λ b) is kept. -/
noncomputable def bindingKernel (lam b s w : ℝ) : ℝ := overlapIntegral b s w / (lam*b)

theorem bindingKernel_strict_gap {lam b b' s w : ℝ}
    (hl : 0 < lam) (hb : 0 < b) (hbb : b < b') (hs : 0 ≤ s) :
    bindingKernel lam b' s w < bindingKernel lam b s w := by
  unfold bindingKernel
  have hb' := hb.trans hbb
  calc
    _ < overlapIntegral b s w / (lam*b') := (div_lt_div_iff_of_pos_right
      (mul_pos hl hb')).mpr (overlap_strict_gap hb hbb hs)
    _ ≤ _ := div_le_div_of_nonneg_left (overlap_pos hb hs).le (mul_pos hl hb)
      (mul_le_mul_of_nonneg_left hbb.le hl.le)

theorem bindingKernel_strict_slip {lam b s s' w : ℝ}
    (hl : 0 < lam) (hb : 0 < b) (hw : 0 < w) (hs : 0 ≤ s) (hss : s < s') :
    bindingKernel lam b s' w < bindingKernel lam b s w :=
  (div_lt_div_iff_of_pos_right (mul_pos hl hb)).mpr (overlap_strict_slip hb hw hs hss)

/-- At two physical bound-state roots at fixed J, λ, E_c, w, the ground
energy increases strictly with slip. We do not require a numerical
implicit differentiation or a spectrally unresolved fit. -/
theorem bound_energy_increases_with_slip {lam J ref b b' s s' w : ℝ}
    (hl : 0 < lam) (hJ : 0 < J) (hb : 0 < b) (hb' : 0 < b') (hw : 0 < w)
    (hs : 0 ≤ s) (hss : s < s')
    (root₁ : 1 = J * bindingKernel lam b s w)
    (root₂ : 1 = J * bindingKernel lam b' s' w) :
    ref + J - lam*b^2 < ref + J - lam*(b')^2 := by
  have hlt : b' < b := by
    by_contra! hle
    have heq : bindingKernel lam b' s' w = bindingKernel lam b s w := by
      apply mul_left_cancel₀ hJ.ne'
      rw [← root₁, ← root₂]
    have h₁ := bindingKernel_strict_slip hl hb' hw hs hss
    have h₂ : bindingKernel lam b' s w ≤ bindingKernel lam b s w := by
      rcases hle.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (bindingKernel_strict_gap hl hb h hs).le
    exact (ne_of_lt (h₁.trans_le h₂)) heq
  have hsq : b'^2 < b^2 := by nlinarith
  have hm := mul_lt_mul_of_pos_left hsq hl
  linarith


/-- Exact analytic derivative of the slip overlap, including at the
physical matching point s=0. A two-sided neighborhood is handled by
the positive bound on sech, not assumed integrability off the branch. -/
theorem overlap_hasDerivAt_matching {b w : ℝ} (hb : 0 < b) (hw : 0 < w) :
    HasDerivAt (fun s => overlapIntegral b s w)
      (∫ t in Ioi (0:ℝ), -(slipFactor w t * weight b 0 w t)) 0 := by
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
  have hp : Continuous (P 0) := by
    have hsech : Continuous sech := Real.continuous_cosh.inv₀ (fun t => (Real.cosh_pos t).ne')
    have hslip : Continuous (slipFactor w) := (continuous_const.sub hsech).div_const _
    exact (hslip.mul (weight_continuous b 0 w)).neg
  have hbI : Integrable (fun t : ℝ => (c * Real.exp c) * Real.exp (-b*t)) μ := by
    exact (exp_neg_integrableOn_Ioi 0 hb).const_mul _
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s => weight b s w) (F' := P)
    (s := Ioo (-1:ℝ) 1) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall (fun s => (weight_continuous b s w).aestronglyMeasurable))
    (weight_integrable hb (le_refl _)) hp.aestronglyMeasurable _ hbI _).2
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

/-- At matching `∂_s F<0` as an actual two-sided derivative. -/
theorem binding_hasDerivAt_matching_neg {lam b w : ℝ}
    (hl : 0 < lam) (hb : 0 < b) (hw : 0 < w) :
    ∃ g < 0, HasDerivAt (fun s => bindingKernel lam b s w) g 0 := by
  let f := fun t => -(slipFactor w t * weight b 0 w t)
  have hd := overlap_hasDerivAt_matching hb hw
  have hf : IntegrableOn f (Ioi 0) := by
    apply ((exp_neg_integrableOn_Ioi 0 hb).const_mul ((4*w^2)⁻¹)).mono'
    · have hc : Continuous (slipFactor w) :=
        (continuous_const.sub (Real.continuous_cosh.inv₀ (fun t => (Real.cosh_pos t).ne'))).div_const _
      exact (hc.mul (weight_continuous b 0 w)).neg.aestronglyMeasurable
    · filter_upwards with t
      have hnn : 0 ≤ slipFactor w t :=
        div_nonneg (sub_nonneg.mpr (sech_le_one _)) (by positivity)
      have hle : slipFactor w t ≤ (4*w^2)⁻¹ := by
        unfold slipFactor
        rw [← one_div]
        exact div_le_div_of_nonneg_right (by linarith [sech_pos t]) (by positivity)
      change ‖-(slipFactor w t * weight b 0 w t)‖ ≤ _
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hnn (weight_pos b 0 w t).le)]
      have he : weight b 0 w t ≤ Real.exp (-b*t) := by
        simp [weight]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (sech_le_one _)
      exact mul_le_mul hle he (weight_pos b 0 w t).le (by positivity)
  have hi : (∫ t in Ioi (0:ℝ), f t) < 0 := by
    simpa using (strict_integral_of_pointwise hf (integrable_zero _ _ _)
      (fun t ht => neg_lt_zero.mpr (mul_pos (slipFactor_pos hw ht) (weight_pos b 0 w t))))
  exact ⟨_, div_neg_of_neg_of_pos hi (mul_pos hl hb), hd.div_const _⟩

/-- Exact integral moments A₁, A₂ in the source formula at matching. -/
noncomputable def matchingMomentOne (b : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), Real.exp (-b*t) * sech t

noncomputable def matchingMomentTwo (b : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), (Real.exp (-b*t) * sech t)*sech t

theorem matchingMomentOne_integrand {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t => Real.exp (-b*t)*sech t) (Ioi (0:ℝ)) := by
  have h := weight_integrable (b := b) (s := 0) (w := 1) hb (le_refl _)
  exact h.congr (Filter.Eventually.of_forall (fun t => by simp [weight]))

theorem matchingMomentTwo_integrand {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t => (Real.exp (-b*t)*sech t)*sech t) (Ioi (0:ℝ)) := by
  have hc : Continuous sech := Real.continuous_cosh.inv₀ (fun t => (Real.cosh_pos t).ne')
  refine (matchingMomentOne_integrand hb).mono' ?_ ?_
  · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc).mul hc).aestronglyMeasurable
  · filter_upwards with t
    have he := mul_pos (Real.exp_pos (-b*t)) (sech_pos t)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos he (sech_pos t))]
    exact mul_le_of_le_one_right he.le (sech_le_one t)

theorem matching_moments_ordered {b : ℝ} (hb : 0 < b) :
    0 < matchingMomentTwo b ∧ matchingMomentTwo b < matchingMomentOne b := by
  have h₂ := matchingMomentTwo_integrand hb
  refine ⟨?_, ?_⟩
  · simpa [matchingMomentTwo] using strict_integral_of_pointwise
      (integrable_zero _ _ _) h₂
      (fun t _ => mul_pos (mul_pos (Real.exp_pos (-b*t)) (sech_pos t)) (sech_pos t))
  · apply strict_integral_of_pointwise h₂ (matchingMomentOne_integrand hb)
    intro t ht
    simpa only [mul_one] using mul_lt_mul_of_pos_left (sech_lt_one ht)
      (mul_pos (Real.exp_pos (-b*t)) (sech_pos t))

/-- The matching derivative is −(A₁−A₂)/(4w² λb), using the paper's
moments, not inferred from strict monotonicity alone. -/
theorem binding_deriv_matching_moments {lam b w : ℝ}
    (hb : 0 < b) (hw : 0 < w) :
    HasDerivAt (fun s => bindingKernel lam b s w)
      (-((matchingMomentOne b - matchingMomentTwo b)/(4*w^2))/(lam*b)) 0 := by
  have he (t : ℝ) :
      -(slipFactor w t * weight b 0 w t) =
        (-(4*w^2)⁻¹) * ((Real.exp (-b*t)*sech t) - (Real.exp (-b*t)*sech t)*sech t) := by
    simp [slipFactor, weight, div_eq_mul_inv]
    ring
  have hi :
      (∫ t in Ioi (0:ℝ), -(slipFactor w t * weight b 0 w t)) =
        -((matchingMomentOne b - matchingMomentTwo b)/(4*w^2)) := by
    simp_rw [he]
    rw [integral_const_mul, integral_sub (matchingMomentOne_integrand hb) (matchingMomentTwo_integrand hb)]
    unfold matchingMomentOne matchingMomentTwo
    ring
  rw [← hi]
  exact (overlap_hasDerivAt_matching hb hw).div_const _

end SAQG.Foundation.ContactAnalysis
