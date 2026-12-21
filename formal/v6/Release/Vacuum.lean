import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Lines 9264–9279: ultraviolet asymptotics of the continuum supported
overlap. The spectral input is explicit: for t=log(s/m)>0,
s² Σₐ|vₐ(s)|² / t² is the bounded measurable A(t) with a high-energy limit.
No assertion is made that the complete gravitational vacuum has the same norm.
-/
namespace SAQG.Release.Vacuum
open MeasureTheory Set Filter
open scoped Interval Topology

noncomputable def window (L u : ℝ) : ℝ := (1+Real.exp ((u-1)*L))⁻¹

private theorem window_nonneg (L u : ℝ) : 0 ≤ window L u := by
  unfold window
  positivity

private theorem window_le_one (L u : ℝ) : window L u ≤ 1 := by
  unfold window
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos ((u-1)*L)])

private theorem window_le_exp (L u : ℝ) (hL : 1 ≤ L) :
    window L u ≤ Real.exp (1-u) := by
  by_cases hu : u ≤ 1
  · exact (window_le_one L u).trans (by simpa using (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hu)))
  · have h₀ : 0 ≤ u-1 := by linarith
    have hp : u-1 ≤ (u-1)*L := by nlinarith
    have he := Real.exp_le_exp.mpr hp
    have hh : 0 < Real.exp (u-1) := Real.exp_pos _
    rw [show 1-u = -(u-1) by ring, Real.exp_neg]
    unfold window
    exact inv_anti₀ hh (by linarith)

private theorem window_limit (u : ℝ) (hu : u ≠ 1) :
    Tendsto (fun L => window L u) atTop (𝓝 (if u<1 then 1 else 0)) := by
  unfold window
  by_cases hl : u < 1
  · rw [ite_eq_left hl]
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by linarith : u-1<0)).2 tendsto_id)
    convert ((tendsto_const_nhds (x := (1:ℝ))).add h).inv₀ (by norm_num) using 1
    all_goals simp
  · rw [ite_eq_right hl]
    have hu' : 0 < u-1 := by linarith [lt_of_le_of_ne (not_lt.mp hl) (Ne.symm hu)]
    have ht := Real.tendsto_exp_atTop.comp
      ((tendsto_const_mul_atTop_of_pos hu').2 tendsto_id)
    have hd := tendsto_atTop_add_const_left atTop 1 ht
    exact tendsto_inv_atTop_zero.comp hd

private theorem bound_integrable (M : ℝ) :
    IntegrableOn (fun u : ℝ => M*Real.exp 1*(u^2*Real.exp (-u))) (Ioi 0) := by
  refine Integrable.const_mul ?_ _
  change IntegrableOn (fun x : ℝ => x^2 * Real.exp (-x)) (Ioi 0)
  simpa [Real.rpow_two, Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 2) (by norm_num) (by norm_num))

/-- On the log-energy scale, the retarded Stieltjes denominator yields a
smooth window converging a.e. to the unit interval. The coefficient 1/3
comes from the exact integral of u², not a sharp-cutoff assumption. -/
theorem window_integral_limit (A : ℝ → ℝ) (hA : Measurable A) (C M : ℝ)
    (hlim : Tendsto A atTop (𝓝 C)) (hBound : ∀ t>0, |A t| ≤ M) :
    Tendsto (fun L : ℝ => ∫ u in Ioi 0, A (u*L) * u^2 * window L u)
      atTop (𝓝 (C/3)) := by
  let f := fun u : ℝ => (Iio (1:ℝ)).indicator (fun u => C*u^2) u
  have hD : Tendsto (fun L : ℝ => ∫ u in Ioi 0, A (u*L) * u^2 * window L u)
      atTop (𝓝 (∫ u in Ioi 0, f u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => M*Real.exp 1*(u^2*Real.exp (-u))) ?_ ?_ (bound_integrable M) ?_
    · exact Eventually.of_forall (fun L =>
        (((hA.comp (measurable_id.mul_const L)).mul (measurable_id.pow_const _)).mul
          ((measurable_const.add ((Real.continuous_exp.measurable).comp
            ((measurable_id.sub_const 1).mul_const L))).inv)).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall ?_)
      intro u hu
      have hp : 0 < u*L := mul_pos hu (by linarith)
      have hnon := window_nonneg L u
      have hM : 0 ≤ M := (abs_nonneg _).trans (hBound _ hp)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_nonneg hnon]
      calc
        _ ≤ M*u^2*window L u := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hBound _ hp) (sq_nonneg _)) hnon
        _ ≤ M*Real.exp 1*(u^2*Real.exp (-u)) := by
          have hw := mul_le_mul_of_nonneg_left (window_le_exp L u hL) (mul_nonneg hM (sq_nonneg u))
          rw [show 1-u = 1 + -u by ring, Real.exp_add] at hw
          convert hw using 1; ring
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [volume.ae_ne (1:ℝ)] with u hu
      intro hpos
      have hA' := hlim.comp ((tendsto_const_mul_atTop_of_pos hpos).2 tendsto_id)
      have hh := (hA'.mul_const (u^2)).mul (window_limit u hu)
      by_cases h : u<1
      · simpa [Function.comp_def, f, h] using hh
      · simpa [Function.comp_def, f, h] using hh
  have hVal : (∫ u in Ioi (0:ℝ), f u) = C/3 := by
    unfold f
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    rw [show Iio (1:ℝ) ∩ Ioi 0 = Ioo 0 1 by ext x; simp [and_comm] ]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (zero_le_one)]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  simpa only [hVal] using hD

/-- Proper squared-energy spectral density, literally s⁻² log²(s/m) A(log(s/m)).
It represents Σₐ|vₐ(s)|² on the smooth logarithmic tail. -/
noncomputable def supportedTail (m : ℝ) (A : ℝ → ℝ) (s : ℝ) : ℝ :=
  A (Real.log (s/m)) * (Real.log (s/m))^2 / s^2

noncomputable def highEnergyPart (m : ℝ) (A : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ s in Ioi m, (s*z/(s+z))*supportedTail m A s

/-- The logarithmic measure conversion s=m exp(Lu), with all Jacobian
factors and the energy transfer denominator retained. -/
theorem logarithmic_change (m L : ℝ) (hm : 0 < m) (hL : 0 < L) (A : ℝ → ℝ) :
    highEnergyPart m A (m*Real.exp L)/L^3 =
      ∫ u in Ioi (0:ℝ), A (u*L)*u^2*window L u := by
  unfold highEnergyPart
  let g := fun s : ℝ => s*(m*Real.exp L)/(s+m*Real.exp L)*supportedTail m A s
  change (∫ s in Ioi m, g s)/L^3 = _
  have h₁ := integral_comp_mul_left_Ioi' g (1:ℝ) hm
  rw [mul_one] at h₁
  have h₂ := integral_comp_exp_Ioi (fun x : ℝ => g (m*x)) 0
  rw [Real.exp_zero] at h₂
  rw [← h₁, ← h₂]
  simp only [smul_eq_mul]
  have h₃ := integral_comp_mul_left_Ioi'
    (fun t : ℝ => Real.exp t * g (m*Real.exp t)) (0:ℝ) hL
  rw [mul_zero] at h₃
  rw [← h₃]
  simp only [smul_eq_mul]
  rw [show m*(L*(∫ u in Ioi (0:ℝ), Real.exp (L*u) * g (m*Real.exp (L*u))))/L^3 =
      (m*L/L^3)*(∫ u in Ioi (0:ℝ), Real.exp (L*u) * g (m*Real.exp (L*u))) by ring,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  unfold g supportedTail window
  simp only [mul_div_cancel_left₀ _ hm.ne', Real.log_exp, Real.exp_sub,
    show (u-1)*L = L*u-L by ring]
  have he : 0 < Real.exp L := Real.exp_pos _
  have hu0 : 0 < Real.exp (L*u) := Real.exp_pos _
  field_simp [hm.ne', hL.ne', he.ne', hu0.ne',
    show m*Real.exp (L*u) + m*Real.exp L ≠ 0 by positivity,
    show 1 + Real.exp (L*u) / Real.exp L ≠ 0 by positivity]
  ring

/-- z(B₀-zV) ∼ C log³(z/m)/3 on the normalized positive continuum tail.
The manuscript's C is cInf times the squared high-energy K coefficient
divided by F². Compact low-energy spectral weight is treated separately. -/
theorem ultraviolet_tail (m : ℝ) (hm : 0 < m) (A : ℝ → ℝ) (hA : Measurable A)
    (C M : ℝ) (hlim : Tendsto A atTop (𝓝 C)) (hBound : ∀ t>0, |A t| ≤ M) :
    Tendsto (fun L : ℝ => highEnergyPart m A (m*Real.exp L)/L^3)
      atTop (𝓝 (C/3)) := by
  apply (window_integral_limit A hA C M hlim hBound).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact (logarithmic_change m L hm hL A).symm

/-- Connect the scaled coefficient to the exact profiles used at rev:profiles.
In this definition C₀ is the high-energy coefficient of K, and c has the
total channel-coupling magnitude. -/
noncomputable def profileCoefficient (c K : ℝ → ℝ) (m F t : ℝ) : ℝ :=
  c (m*Real.exp t) * (K (m*Real.exp t)/t)^2 / F^2

theorem profile_tail_identity (c K : ℝ → ℝ) (m F s : ℝ) (hm : 0 < m) (hs : m<s) :
    supportedTail m (profileCoefficient c K m F) s = c s * (K s/(F*s))^2 := by
  have hs0 := lt_trans hm hs
  have hsm : 1 < s/m := (lt_div_iff₀ hm).mpr (by simpa using hs)
  have ht := (Real.log_pos hsm).ne'
  unfold supportedTail profileCoefficient
  rw [Real.exp_log (div_pos hs0 hm), mul_div_cancel₀ s hm.ne']
  by_cases hF : F = 0
  · simp [hF]
  · field_simp [hF, ht, hs0.ne']

theorem actual_supported_tail (c K : ℝ → ℝ) (m F C₀ cInf M : ℝ)
    (hm : 0 < m) (_hF : 0 < F)
    (hcM : Measurable c) (hKM : Measurable K)
    (hK : Tendsto (fun t : ℝ => K (m*Real.exp t)/t) atTop (𝓝 C₀))
    (hc : Tendsto c atTop (𝓝 cInf))
    (hbound : ∀ t>0, |profileCoefficient c K m F t| ≤ M) :
    Tendsto (fun L : ℝ =>
      (∫ s in Ioi m, (s*(m*Real.exp L)/(s+m*Real.exp L)) *
        (c s * (K s/(F*s))^2))/L^3) atTop (𝓝 (cInf*C₀^2/(3*F^2))) := by
  have hp : Tendsto (fun t : ℝ => m*Real.exp t) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop hm
  have hCoeff : Tendsto (profileCoefficient c K m F) atTop (𝓝 (cInf*C₀^2/F^2)) :=
    ((hc.comp hp).mul (hK.pow 2)).div_const _
  have hMeas : Measurable (profileCoefficient c K m F) := by
    unfold profileCoefficient
    fun_prop
  have hRes := ultraviolet_tail m hm (profileCoefficient c K m F) hMeas _ M hCoeff hbound
  have hLimit : (cInf*C₀^2/F^2)/3 = cInf*C₀^2/(3*F^2) := by ring
  rw [hLimit] at hRes
  apply hRes.congr
  intro L
  unfold highEnergyPart
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  rw [profile_tail_identity c K m F s hm hs]

#print axioms profile_tail_identity
#print axioms actual_supported_tail
#print axioms window_integral_limit
#print axioms logarithmic_change
#print axioms ultraviolet_tail
end SAQG.Release.Vacuum
