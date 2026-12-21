import Release.Scattering
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Lower-lip limits of actual Bochner Stieltjes transforms, not an
assumed identification of the cut with its density. -/

namespace SAQG.Release.Boundary
open Set Filter MeasureTheory Complex ProbabilityTheory
open scoped Topology ENNReal

/-- The real kernel in the imaginary part of `(y-s-iε)⁻¹`. -/
noncomputable def poisson (s ε y : ℝ) : ℝ := ε / ((y-s)^2+ε^2)

private theorem reference_integral :
    (∫ u : ℝ, (1 + u^2)⁻¹) = Real.pi := by
  have h := integral_cauchyPDFReal_eq_one 0 (γ := 1) (by norm_num)
  simp only [cauchyPDFReal, NNReal.coe_one, mul_one, sub_zero, one_pow,
    integral_const_mul] at h
  simpa only [add_comm (1 : ℝ)] using
    ((inv_mul_eq_iff_eq_mul₀ Real.pi_ne_zero).mp h |>.trans (mul_one _))

private theorem reference_integrable :
    Integrable (fun u : ℝ => (1+u^2)⁻¹) := by
  apply Integrable.of_integral_ne_zero
  rw [reference_integral]
  exact Real.pi_ne_zero

/-- Scaling the full-line Lorentz kernel about the pole converts the
singular limit to ordinary dominated convergence. -/
theorem poisson_scale (f : ℝ → ℝ) (s ε : ℝ) (he : 0 < ε) :
    (∫ y : ℝ, f y * poisson s ε y) = ∫ u : ℝ, f (s+ε*u) * (1+u^2)⁻¹ := by
  let g := fun y : ℝ => f y * poisson s ε y
  have htrans : (∫ y : ℝ, g (s+y)) = ∫ y : ℝ, g y := by
    rw [show (fun y : ℝ => g (s+y)) = (fun y : ℝ => g (y+s)) from by
      funext y; rw [add_comm]]
    exact integral_add_right_eq_self g s
  have hcalc (u : ℝ) : g (s+ε*u) = ε⁻¹ * (f (s+ε*u)*(1+u^2)⁻¹) := by
    dsimp [g, poisson]
    rw [add_sub_cancel_left, mul_pow, show ε^2*u^2 + ε^2 = ε^2*(1+u^2) by ring]
    have hy : 0 < 1+u^2 := by positivity
    field_simp [he.ne', hy.ne']
  have hscale := Measure.integral_comp_mul_left (fun y : ℝ => g (s+y)) ε
  simp only [abs_of_pos (inv_pos.mpr he), smul_eq_mul] at hscale
  have h : ε⁻¹ * (∫ u : ℝ, f (s+ε*u)*(1+u^2)⁻¹) = ε⁻¹ * ∫ y : ℝ, g y := by
    rw [← htrans, ← hscale, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (fun u => (hcalc u).symm))
  exact (mul_left_cancel₀ (inv_ne_zero he.ne') h).symm

/-- Poisson boundary-value lemma at a fixed energy. No global continuity
assumption: measurability and a bound on the extended density suffice. -/
theorem poisson_tendsto (f : ℝ → ℝ) (s M : ℝ) (hM : ∀ y, |f y| ≤ M)
    (hf : Measurable f) (hs : ContinuousAt f s) :
    Tendsto (fun ε : ℝ => ∫ y : ℝ, f y * poisson s ε y) (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi * f s)) := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have hD : Tendsto (fun ε : ℝ => ∫ u : ℝ, f (s+ε*u)*(1+u^2)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ u : ℝ, f s*(1+u^2)⁻¹)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun u : ℝ => M*(1+u^2)⁻¹)
    · exact .of_forall (fun ε => ((hf.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable)
    · exact .of_forall (fun ε => ae_of_all _ (fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1+u^2)⁻¹)]
        exact mul_le_mul_of_nonneg_right (hM _) (by positivity)))
    · exact reference_integrable.const_mul M
    · exact ae_of_all _ (fun u => by
        have h : Tendsto (fun ε : ℝ => s+ε*u) (𝓝[>] (0:ℝ)) (𝓝 s) := by
          have ht : ContinuousWithinAt (fun ε : ℝ => s+ε*u) (Ioi 0) 0 :=
            (show ContinuousAt (fun ε : ℝ => s+ε*u) 0 by fun_prop).continuousWithinAt
          simpa [ContinuousWithinAt] using ht
        exact (hs.tendsto.comp h).mul_const _)
  rw [integral_const_mul, reference_integral, mul_comm (f s)] at hD
  exact hD.congr' (he.mono (fun ε hε => (poisson_scale f s ε hε).symm))

#print axioms poisson_scale
#print axioms poisson_tendsto

/-- The actual complex lower-lip denominator. -/
noncomputable def denominator (s ε y : ℝ) : ℂ := (↑(y-s):ℂ) - (↑ε:ℂ)*I

/-- Bochner transform of a density, extended by zero below its support
when representing the clamped/released probability in Part V. -/
noncomputable def stieltjes (f : ℝ → ℝ) (s ε : ℝ) : ℂ :=
  ∫ y : ℝ, (f y:ℂ) / denominator s ε y

private theorem denominator_re (s ε y : ℝ) : (denominator s ε y).re = y-s := by
  simp [denominator, Complex.mul_re]
private theorem denominator_im (s ε y : ℝ) : (denominator s ε y).im = -ε := by
  simp [denominator, Complex.mul_im]

theorem resolvent_integrable (f : ℝ → ℝ) (s ε : ℝ) (he : 0 < ε) (hf : Measurable f)
    (hweight : Integrable (fun y : ℝ => f y/(1+|y|))) :
    Integrable (fun y : ℝ => (f y:ℂ) / denominator s ε y) := by
  let C := 1+(1+|s|)/ε
  apply (hweight.norm.const_mul C).mono'
  · apply Measurable.aestronglyMeasurable
    exact (Complex.continuous_ofReal.measurable.comp hf).div (by unfold denominator; fun_prop)
  · exact ae_of_all _ (fun y => by
      have hε : ε ≤ ‖denominator s ε y‖ := by
        calc ε = |(denominator s ε y).im| := by rw [denominator_im, abs_neg, abs_of_pos he]
        _ ≤ _ := Complex.abs_im_le_norm _
      have hy : |y-s| ≤ ‖denominator s ε y‖ := by
        rw [← denominator_re s ε y]
        exact Complex.abs_re_le_norm _
      have hden := he.trans_le hε
      have hnorm : 1+|y| ≤ C * ‖denominator s ε y‖ := by
        have hunit : 1 ≤ ‖denominator s ε y‖/ε := (le_div_iff₀ he).2 (by simpa)
        have ht : |y| ≤ |y-s| + |s| := by
          simpa only [sub_add_cancel] using abs_add_le (y-s) s
        have hm := mul_le_mul_of_nonneg_left hunit (show 0 ≤ 1 + |s| by positivity)
        calc 1+|y| ≤ ‖denominator s ε y‖+(1+|s|) := by linarith
             _ ≤ ‖denominator s ε y‖+(1+|s|)*(‖denominator s ε y‖/ε) := by linarith
             _ = C * ‖denominator s ε y‖ := by dsimp [C]; ring
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs (f y), Real.norm_eq_abs (f y/(1+|y|)), abs_div, abs_of_pos (by positivity : 0 < 1+|y|)]
      apply (div_le_iff₀ hden).2
      calc |f y| = (|f y|/(1+|y|))*(1+|y|) := by
             field_simp [show 0 < 1+|y| by positivity]
           _ ≤ (|f y|/(1+|y|))*(C*‖denominator s ε y‖) :=
             mul_le_mul_of_nonneg_left hnorm (by positivity)
           _ = _ := by ring)

private theorem stieltjes_im_integrand (f : ℝ → ℝ) (s ε y : ℝ) :
    ((f y:ℂ) / denominator s ε y).im = f y * poisson s ε y := by
  simp [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.normSq_apply,
    denominator_re, denominator_im, poisson, pow_two]

/-- Equation rev:H's boundary sign and rev:elastic's production
normalization follow from the lower-lip convention; switching lips would
reverse the sign. The weighted integrability is enough even if the
unweighted density has infinite mass. -/
theorem stieltjes_im_tendsto (f : ℝ → ℝ) (s M : ℝ) (hM : ∀ y, |f y| ≤ M)
    (hf : Measurable f) (hs : ContinuousAt f s)
    (hweight : Integrable (fun y : ℝ => f y/(1+|y|))) :
    Tendsto (fun ε : ℝ => (stieltjes f s ε).im) (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi * f s)) := by
  apply (poisson_tendsto f s M hM hf hs).congr'
  filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin] with ε he
  unfold stieltjes
  have h := Complex.imCLM.integral_comp_comm (resolvent_integrable f s ε he hf hweight)
  simp only [Complex.imCLM_apply] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ (fun y => (stieltjes_im_integrand f s ε y).symm))

#print axioms resolvent_integrable
#print axioms stieltjes_im_tendsto

/-- The retarded lower lip tends to its timelike real argument. -/
private theorem lower_lip_tendsto (s : ℝ) :
    Tendsto (fun ε : ℝ => denominator s ε 0) (𝓝[>] (0:ℝ)) (𝓝 (-(s:ℂ))) := by
  have h : ContinuousWithinAt (denominator s · 0) (Ioi 0) 0 :=
    (show ContinuousAt (denominator s · 0) 0 by unfold denominator; fun_prop).continuousWithinAt
  simpa [ContinuousWithinAt, denominator] using h

/-- The massless pole in rev:released has zero imaginary limit at positive
energy, so the cut sees just the continuous massive density. -/
theorem released_im_tendsto (n : ℝ → ℝ) (F s M : ℝ) (hF : 0 < F) (hs : 0 < s)
    (hM : ∀ y, |n y| ≤ M) (hn : Measurable n) (hns : ContinuousAt n s)
    (hweight : Integrable (fun y : ℝ => n y/(1+|y|))) :
    Tendsto (fun ε : ℝ => (((F:ℂ) * denominator s ε 0)⁻¹ + stieltjes n s ε).im)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.pi * n s)) := by
  have hne : (F:ℂ) * -(s:ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hF.ne')
    (neg_ne_zero.mpr (by exact_mod_cast hs.ne'))
  have h := ((lower_lip_tendsto s).const_mul (F:ℂ)).inv₀ hne
  have hi := Complex.continuous_im.continuousAt.tendsto.comp h
  have hzero : (((F:ℂ) * -(s:ℂ))⁻¹).im = 0 := by
    simp [Complex.inv_im, Complex.mul_im]
  rw [hzero] at hi
  simpa only [Complex.add_im, zero_add, Function.comp_apply] using
    hi.add (stieltjes_im_tendsto n s M hM hn hns hweight)

/-- rev:inverse, including the Stieltjes-density identification. This
consumes the representation rev:released itself and the full K boundary
limit; it does not assume the answer for the density of the reciprocal. -/
theorem released_density_formula (n : ℝ → ℝ) (F s M ρ : ℝ) (K : ℝ → ℂ) (K₀ : ℂ)
    (hF : 0 < F) (hs : 0 < s) (hM : ∀ y, |n y| ≤ M) (hn : Measurable n)
    (hns : ContinuousAt n s) (hweight : Integrable (fun y : ℝ => n y/(1+|y|)))
    (hk : Tendsto K (𝓝[>] (0:ℝ)) (𝓝 K₀)) (hK₀ : K₀ ≠ 0) (hρ : ρ = -2*K₀.im)
    (hrep : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      (K ε)⁻¹ = ((F:ℂ) * denominator s ε 0)⁻¹ + stieltjes n s ε) :
    n s = ρ / ((2*Real.pi) * Complex.normSq K₀) := by
  have : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hi := (Complex.continuous_im.continuousAt.tendsto.comp (hk.inv₀ hK₀)).congr'
    (hrep.mono fun ε h => congrArg Complex.im h)
  have hlim := tendsto_nhds_unique hi (released_im_tendsto n F s M hF hs hM hn hns hweight)
  rw [← Scattering.released_density K₀ ρ hρ, hlim]
  field_simp [Real.pi_ne_zero]

/-- rev:elastic at forward angle: the genuine continuum Stieltjes
exchange yields the positive on-shell coefficient. The continuity and
weighted tail hypotheses refer to the physical density `g² n`. -/
theorem elastic_forward_cut (g n : ℝ → ℝ) (s F M : ℝ)
    (hM : ∀ y, |g y^2*n y| ≤ M) (hf : Measurable (fun y => g y^2*n y))
    (hs : ContinuousAt (fun y => g y^2*n y) s)
    (hweight : Integrable (fun y : ℝ => (g y^2*n y)/(1+|y|))) :
    Tendsto (fun ε : ℝ =>
      (((s^6/(12*F^2):ℝ):ℂ) * stieltjes (fun y => g y^2*n y) s ε).im)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.pi*s^6/(12*F^2)*g s^2*n s)) := by
  have h := (stieltjes_im_tendsto (fun y => g y^2*n y) s M hM hf hs hweight).const_mul
    (s^6/(12*F^2))
  have hc (ε : ℝ) :
      (((s^6/(12*F^2):ℝ):ℂ) * stieltjes (fun y => g y^2*n y) s ε).im =
        (s^6/(12*F^2))*(stieltjes (fun y => g y^2*n y) s ε).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  simp_rw [hc]
  convert h using 2
  ring

/-- First analytic step in rev:log: for the clamped weighted density
`f(y)dy = y dP(y)`, the full boundary value (if it exists) has phase in
`[0,π]`. The imaginary boundary value in this statement is derived, not
assumed. This does not itself prove the subtracted dispersion identity. -/
theorem clamped_normalized_phase (f : ℝ → ℝ) (s M : ℝ) (H₀ : ℂ)
    (hM : ∀ y, |f y| ≤ M) (hf : Measurable f) (hs : ContinuousAt f s)
    (hweight : Integrable (fun y : ℝ => f y/(1+|y|))) (hpos : 0 ≤ f s)
    (hH : Tendsto (fun ε => stieltjes f s ε) (𝓝[>] (0:ℝ)) (𝓝 H₀)) :
    H₀.im = Real.pi * f s ∧ H₀.arg / Real.pi ∈ Icc 0 1 := by
  have : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have him : H₀.im = Real.pi*f s := tendsto_nhds_unique
    (Complex.continuous_im.continuousAt.tendsto.comp hH)
    (stieltjes_im_tendsto f s M hM hf hs hweight)
  refine ⟨him, div_nonneg (Complex.arg_nonneg_iff.2 ?_) Real.pi_pos.le, ?_⟩
  · rw [him]
    positivity
  · exact (div_le_iff₀ Real.pi_pos).2 (by simpa using Complex.arg_le_pi H₀)

#print axioms released_im_tendsto
#print axioms released_density_formula
#print axioms elastic_forward_cut
#print axioms clamped_normalized_phase

/-- The first-order probability of the specified spin-two incident
channel uses P₂(1)=1 and the paper's `32π(2·2+1)` partial-wave
normalization. No assertion about a nonperturbative S matrix. -/
theorem elastic_probability_limit (g n : ℝ → ℝ) (s F M : ℝ)
    (hM : ∀ y, |g y^2*n y| ≤ M) (hf : Measurable (fun y => g y^2*n y))
    (hs : ContinuousAt (fun y => g y^2*n y) s)
    (hweight : Integrable (fun y : ℝ => (g y^2*n y)/(1+|y|))) (hn : 0 ≤ n s) :
    let amp := fun ε : ℝ =>
      (((s^6/(12*F^2):ℝ):ℂ) * stieltjes (fun y => g y^2*n y) s ε)
    let C₂ := Real.pi*s^6/(12*F^2)*g s^2*n s
    Tendsto (fun ε : ℝ => 4 * ((((160*Real.pi)⁻¹:ℝ):ℂ) * amp ε).im)
      (𝓝[>] (0:ℝ)) (𝓝 (C₂/(40*Real.pi))) ∧ 0 ≤ C₂/(40*Real.pi) := by
  intro amp C₂
  have hh : Tendsto (fun ε => (amp ε).im) (𝓝[>] (0:ℝ)) (𝓝 C₂) :=
    elastic_forward_cut g n s F M hM hf hs hweight
  have hm := hh.const_mul ((40*Real.pi)⁻¹)
  have he (ε : ℝ) : 4 * ((((160*Real.pi)⁻¹:ℝ):ℂ) * amp ε).im =
      ((40*Real.pi)⁻¹) * (amp ε).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨?_, div_nonneg (Scattering.absorption_nonnegative F s (g s) (n s) hn)
    (by positivity)⟩
  simpa only [he, div_eq_inv_mul] using hm

#print axioms elastic_probability_limit

/-- In rev:H the weighted complex resolvent criterion is automatic
from the finite clamped density `p = dP/dy`, even though the mass of
`ydP` itself need not be finite. -/
theorem clamped_weighted_integrable (p : ℝ → ℝ) (hp : Integrable p) :
    Integrable (fun y : ℝ => (y*p y)/(1+|y|)) := by
  refine hp.norm.mono' ((aestronglyMeasurable_id.mul hp.aestronglyMeasurable).div₀
    (by fun_prop)) ?_
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs ((y*p y)/(1+|y|)), Real.norm_eq_abs (p y), abs_div, abs_mul,
    abs_of_pos (by positivity : 0 < 1+|y|)]
  exact (div_le_iff₀ (by positivity : 0 < 1+|y|)).2 (by nlinarith [abs_nonneg (p y)])

/-- The already finite released inverse moment from rev:inverse
supplies the transform's weight without positing a new high-energy
decay law. Supported massive spectra can be extended by zero at y=0. -/
theorem released_weighted_integrable (n : ℝ → ℝ) (hn : Measurable n) (hzero : n 0 = 0)
    (hm : Integrable (fun y : ℝ => n y/y)) :
    Integrable (fun y : ℝ => n y/(1+|y|)) := by
  refine hm.norm.mono' ((hn.div (by fun_prop)).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y = 0
  · simp [hy, hzero]
  · rw [Real.norm_eq_abs (n y/(1+|y|)), Real.norm_eq_abs (n y/y), abs_div, abs_div,
      abs_of_pos (by positivity : 0 < 1+|y|)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr hy) (by linarith)

#print axioms clamped_weighted_integrable
#print axioms released_weighted_integrable

/-- For a positive spectral density this is literally the resolvent
integrated against its positive, absolutely continuous spectral measure. -/
theorem stieltjes_withDensity (f : ℝ → ℝ) (s ε : ℝ)
    (hf : Measurable f) (hpos : ∀ y, 0 ≤ f y) :
    (∫ y : ℝ, (denominator s ε y)⁻¹ ∂(volume.withDensity (fun y => ENNReal.ofReal (f y)))) =
      stieltjes f s ε := by
  change (∫ y : ℝ, (denominator s ε y)⁻¹ ∂(volume.withDensity
    (fun y => (Real.toNNReal (f y):ℝ≥0∞)))) = _
  rw [integral_withDensity_eq_integral_smul hf.real_toNNReal]
  exact integral_congr_ae (ae_of_all _ (fun y => by
    change (f y).toNNReal • (denominator s ε y)⁻¹ = (f y:ℂ) / denominator s ε y
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hpos y), Complex.real_smul, div_eq_mul_inv]))

#print axioms stieltjes_withDensity

end SAQG.Release.Boundary

