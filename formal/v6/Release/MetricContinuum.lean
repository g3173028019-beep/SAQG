import Release.Boundary
import Release.Scattering
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Metric-only diagnostics immediately preceding rev:released. Exact optical
normalization and the real Euclidean integration-by-parts step in rev:log,
without treating the curved-space measure or the determinant cut as proved. -/
namespace SAQG.Release.MetricContinuum
open MeasureTheory Set Filter Complex
open scoped Interval Topology

private noncomputable def opticalPrimitive (x : ℝ) : ℝ :=
  x/(2*(1-x^2)) + (Real.log (1+x)-Real.log (1-x))/4

private theorem opticalPrimitive_deriv (x : ℝ) (hlo : -1 < x) (hhi : x < 1) :
    HasDerivAt opticalPrimitive ((1-x^2)⁻¹^2) x := by
  have hx0 : 0 < 1-x^2 := by
    nlinarith [mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by linarith)]
  have hd := ((hasDerivAt_id x).pow 2).const_sub 1
  have h1 := (hasDerivAt_id x).div (hd.const_mul 2)
    (show 2*(1-x^2) ≠ 0 by positivity)
  have hl₁ := ((hasDerivAt_id x).const_add 1).log (show 1+x ≠ 0 by linarith)
  have hl₂ := ((hasDerivAt_id x).const_sub 1).log (show 1-x ≠ 0 by linarith)
  have h2 := (hl₁.sub hl₂).div_const 4
  convert h1.add h2 using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply]
    field_simp [hx0.ne', show 1+x ≠ 0 by linarith, show 1-x ≠ 0 by linarith]
    ring

private theorem opticalPrimitive_at (x : ℝ) (hlo : -1 < x) (hhi : x < 1) :
    opticalPrimitive x = (x/(1-x^2)+Real.artanh x)/2 := by
  rw [opticalPrimitive, Real.artanh_eq_half_log ⟨hlo.le,hhi.le⟩,
    Real.log_div (show 1+x ≠ 0 by linarith) (show 1-x ≠ 0 by linarith)]
  have hx0 : 0 < 1-x^2 := by
    nlinarith [mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by linarith)]
  field_simp [hx0.ne']
  ring

private theorem opticalPrimitive_odd (x : ℝ) : opticalPrimitive (-x) = -opticalPrimitive x := by
  simp only [opticalPrimitive, neg_sq, neg_div, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

/-- Full analytic angular integral and precisely the identical-pair
normalization `1/(32π)` in rev:optical. -/
theorem central_optical_exact (s F b : ℝ) (hF : 0 < F) (hb : 0 < b) (hb1 : b < 1) :
    (∫ x in -b..b, Scattering.centralTreeDensity s F x) =
      s^2/(8*Real.pi*F^2)*(b/(1-b^2)+Real.artanh b) := by
  have hbI : -b ≤ b := by linarith
  have hden (x : ℝ) (hx : x ∈ uIcc (-b) b) : 0 < 1-x^2 := by
    rw [uIcc_of_le hbI] at hx
    have h1 : 0 < 1-x := by linarith [hx.2]
    have h2 : 0 < 1+x := by linarith [hx.1]
    nlinarith [mul_pos h1 h2]
  have hcts : ContinuousOn (fun x : ℝ => (1-x^2)⁻¹^2) (uIcc (-b) b) :=
    ((show Continuous (fun x : ℝ => 1-x^2) by fun_prop).continuousOn.inv₀
      (fun x hx => (hden x hx).ne')).pow 2
  have hd (x : ℝ) (hx : x ∈ uIcc (-b) b) :
      HasDerivAt opticalPrimitive ((1-x^2)⁻¹^2) x := by
    rw [uIcc_of_le hbI] at hx
    exact opticalPrimitive_deriv x (by linarith [hx.1]) (by linarith [hx.2])
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcts.intervalIntegrable
  have heq : (∫ x in -b..b, Scattering.centralTreeDensity s F x) =
      ∫ x in -b..b, s^2/(8*Real.pi*F^2)*(1-x^2)⁻¹^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    unfold Scattering.centralTreeDensity
    field_simp [Real.pi_ne_zero, hF.ne', (hden x hx).ne']
    ring
  rw [heq, intervalIntegral.integral_const_mul, hFTC, opticalPrimitive_odd,
    opticalPrimitive_at b (by linarith) hb1]
  ring

/-- Same optical regulator-independent central contribution as an exact
closed expression with its strictly positive sign. -/
theorem central_optical_exact_pos (s F b : ℝ) (hs : 0 < s) (hF : 0 < F)
    (hb : 0 < b) (hb1 : b < 1) :
    0 < s^2/(8*Real.pi*F^2)*(b/(1-b^2)+Real.artanh b) := by
  rw [← central_optical_exact s F b hF hb hb1]
  exact Scattering.central_optical_positive s F b hs hF hb hb1

/-- The actual clamped response from the normalized positive probability
measure in rev:H. Positivity of P is Lean's measure type, not a signed
quadrature assumption. -/
noncomputable def clampedResponse (P : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (t:ℂ)/((t:ℂ)+z) ∂P

/-- The normalization used by the subtracted log is the actual total
measure one, with support above the strictly positive gap. -/
theorem clamped_at_zero (P : Measure ℝ) [IsProbabilityMeasure P] (a : ℝ)
    (ha : 0 < a) (hP : ∀ᵐ t ∂P, a ≤ t) :
    clampedResponse P 0 = 1 := by
  unfold clampedResponse
  have hi : (fun t : ℝ => (t:ℂ)/((t:ℂ)+0)) =ᵐ[P] (fun _ => (1:ℂ)) :=
    hP.mono (fun t ht => by
      have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast (ha.trans_le ht).ne'
      simp [ht'])
  rw [integral_congr_ae hi]
  simp

noncomputable def logKernel (z t : ℝ) : ℝ := Real.log (1+z/t)

private theorem logKernel_deriv (z t : ℝ) (hz : 0 ≤ z) (ht : 0 < t) :
    HasDerivAt (logKernel z) (-z/(t*(t+z))) t := by
  have hin := ((hasDerivAt_const t z).div (hasDerivAt_id t) ht.ne').const_add 1
  have hpos : 0 < 1+z/t := by positivity
  convert hin.log hpos.ne' using 1
  · rfl
  · simp only [id_eq, Pi.div_apply]
    field_simp [ht.ne', (show 0 < t+z by positivity).ne', hpos.ne']
    ring

private theorem logKernel_tendsto_zero (z : ℝ) :
    Tendsto (logKernel z) atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero
  have ha : Tendsto (fun t : ℝ => 1+z/t) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (hinv.const_mul z).const_add 1
  change Tendsto (fun t : ℝ => Real.log (1+z/t)) atTop (𝓝 0)
  have h := (Real.continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp ha
  change Tendsto (fun t : ℝ => Real.log (1+z/t)) atTop (𝓝 (Real.log 1)) at h
  rw [Real.log_one] at h
  exact h

private theorem phase_kernel_integrable (ξ : ℝ → ℝ) (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (hm : Measurable ξ) (hξ : ∀ t ≥ a, 0 ≤ ξ t ∧ ξ t ≤ 1) :
    IntegrableOn (fun t : ℝ => z*ξ t/(t*(t+z))) (Ioi a) := by
  have hi₀ : IntegrableOn (fun t : ℝ => t^(-2:ℝ)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha
  apply (hi₀.const_mul z).mono' ((measurable_const.mul hm).div (by fun_prop)).aestronglyMeasurable
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ ?_)
  intro t ht
  have ht0 : 0 < t := ha.trans ht
  have hh := hξ t (le_of_lt ht)
  have hden : 0 < t*(t+z) := by positivity
  change ‖z*ξ t/(t*(t+z))‖ ≤ z*(t^(-2:ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hz hh.1) hden.le),
    Real.rpow_neg ht0.le, Real.rpow_two, ← div_eq_mul_inv]
  calc z*ξ t/(t*(t+z)) ≤ z/(t*(t+z)) := by
         apply div_le_div_of_nonneg_right _ hden.le
         simpa only [mul_one] using mul_le_mul_of_nonneg_left hh.2 hz
       _ ≤ z/t^2 := by
         apply div_le_div_of_nonneg_left hz (by positivity)
         nlinarith [mul_nonneg ht0.le hz]

/-- The exact lower-cut phase integration by parts on the physical
Euclidean spectral axis: no monotonicity outside the first window.
The absolute Bochner integrability of the signed derivative form is
stated explicitly rather than being inferred from bounded phase. -/
theorem euclidean_phase_by_parts (ξ ξ' : ℝ → ℝ) (a z : ℝ)
    (ha : 0 < a) (hz : 0 ≤ z) (hm : Measurable ξ) (hzero : ξ a = 0)
    (hξ : ∀ t ≥ a, 0 ≤ ξ t ∧ ξ t ≤ 1)
    (hd : ∀ t ≥ a, HasDerivAt ξ (ξ' t) t)
    (hderiv : IntegrableOn (fun t : ℝ => logKernel z t*ξ' t) (Ioi a)) :
    -(∫ t in Ioi a, z*ξ t/(t*(t+z))) = -(∫ t in Ioi a, logKernel z t*ξ' t) := by
  have hi := phase_kernel_integrable ξ a z ha hz hm hξ
  have htend : Tendsto (fun t : ℝ => logKernel z t*ξ t) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg (logKernel z t*ξ t))) ?_
      (by simpa only [norm_zero] using (logKernel_tendsto_zero z).norm)
    filter_upwards [eventually_ge_atTop a] with t ht
    rw [norm_mul, Real.norm_eq_abs (ξ t), abs_of_nonneg (hξ t ht).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hξ t ht).2
  have hdiff (t : ℝ) (ht : t ∈ Ici a) :
      HasDerivAt (fun t : ℝ => logKernel z t*ξ t)
        (logKernel z t*ξ' t-z*ξ t/(t*(t+z))) t := by
    have h := (logKernel_deriv z t hz (ha.trans_le ht)).mul (hd t ht)
    convert h using 1
    ring
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hdiff (hderiv.sub hi) htend
  rw [integral_sub hderiv hi, hzero, mul_zero, sub_zero] at hFTC
  linarith

/-- The actual normalized lower-cut phase from the complex clamped measure.
At a boundary zero its physical use requires nonvanishing. -/
noncomputable def polePhase (Hlip : ℝ → ℂ) (t : ℝ) : ℝ :=
  (Hlip t).arg/Real.pi

/-- The exact source-level threshold law, not a proven statement here.
A coefficient asymptotic alone does not imply the positive derivative
needed by the continuum optical test; that is a distinct obligation. -/
def FirstWindowThreshold (Hlip : ℝ → ℂ) (a M Kstar : ℝ) : Prop :=
  Tendsto (fun δ : ℝ => polePhase Hlip (a+δ)/(δ*Real.sqrt δ))
    (𝓝[>] (0:ℝ)) (𝓝 (M*Real.sqrt a/(192*Real.pi^2*|Kstar|)))

/-- The continuum one-loop cut identity with the source's kinematic
opening s=4a, instantiated by the same tested phase as rev:log.
This proposition alone does not claim the metric functional measure. -/
def MetricOnlyCutLaw (ξ' : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (forwardCorrection : ℝ → ℂ) (a s : ℝ) : Prop :=
  2*(forwardCorrection s).im = -(∫ t in Ioo a (s/4), W s t*ξ' t)

/-- A real signed continuum optical consequence, once the actual
determinant-cut identity is supplied. No global monotonicity of the
phase or positivity of unexplored helicity channels is assumed. -/
theorem first_window_metric_cut_negative
    (ξ' : ℝ → ℝ) (W : ℝ → ℝ → ℝ) (Δ : ℝ → ℂ) (a s l r : ℝ)
    (hlr : l < r) (hal : a ≤ l) (hrs : r ≤ s/4)
    (hcut : MetricOnlyCutLaw ξ' W Δ a s)
    (hI : IntegrableOn (fun t => W s t*ξ' t) (Ioo a (s/4)))
    (hW : ∀ t ∈ Ioo a (s/4), 0 ≤ W s t) (hξ : ∀ t ∈ Ioo a (s/4), 0 ≤ ξ' t)
    (hWpos : ∀ t ∈ Ioo l r, 0 < W s t) (hξpos : ∀ t ∈ Ioo l r, 0 < ξ' t) :
    2*(Δ s).im < 0 := by
  have hpos : 0 < ∫ t in Ioo a (s/4), W s t*ξ' t := by
    have hn : 0 ≤ᵐ[volume.restrict (Ioo a (s/4))] (fun t => W s t*ξ' t) :=
      (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht =>
        mul_nonneg (hW t ht) (hξ t ht))
    apply (integral_pos_iff_support_of_nonneg_ae hn hI).2
    have hsub : Ioo l r ⊆ Function.support (fun t => W s t*ξ' t) :=
      fun t ht => (mul_pos (hWpos t ht) (hξpos t ht)).ne'
    have hcutset : Ioo l r ⊆ Ioo a (s/4) :=
      fun t ht => ⟨hal.trans_lt ht.1, ht.2.trans_le hrs⟩
    have hmon := measure_mono (μ := volume.restrict (Ioo a (s/4))) hsub
    have hzero : 0 < volume.restrict (Ioo a (s/4)) (Ioo l r) := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hcutset,
        Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    exact hzero.trans_le hmon
  rw [hcut]
  exact neg_lt_zero.mpr hpos

#print axioms central_optical_exact
#print axioms central_optical_exact_pos
#print axioms clamped_at_zero
#print axioms euclidean_phase_by_parts
#print axioms first_window_metric_cut_negative

/-- Uniform bound for the normalized clamped integrand on positive
support, for a fixed point on the lower half-plane. Also controls the
subtracted kernel with its additional inverse factor. -/
theorem clamped_ratio_bound (z : ℂ) (t : ℝ) (hz : z.im < 0) (ht : 0 ≤ t) :
    t ≤ (1+‖z‖/(-z.im))*‖(t:ℂ)+z‖ := by
  have him : -z.im ≤ ‖(t:ℂ)+z‖ := by
    simpa [Complex.add_im, abs_of_neg hz] using Complex.abs_im_le_norm ((t:ℂ)+z)
  have htrat : 1 ≤ ‖(t:ℂ)+z‖/(-z.im) :=
    (le_div_iff₀ (neg_pos.mpr hz)).2 (by simpa)
  have hmul := mul_le_mul_of_nonneg_left htrat (norm_nonneg z)
  have hh : t ≤ ‖(t:ℂ)+z‖+‖z‖ := by
    calc t = ‖((t:ℂ)+z)-z‖ := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
         _ ≤ _ := norm_sub_le _ _
  calc t ≤ ‖(t:ℂ)+z‖+‖z‖ := hh
       _ ≤ ‖(t:ℂ)+z‖+‖z‖*(‖(t:ℂ)+z‖/(-z.im)) := by linarith
       _ = _ := by ring

/-- The actual normalized clamped Stieltjes response lies in the strict
upper half-plane for a lower-half-plane argument; it therefore does not
meet the logarithm's branch cut there. -/
theorem clamped_im_positive (P : Measure ℝ) [IsProbabilityMeasure P] (a : ℝ)
    (ha : 0 < a) (hP : ∀ᵐ t ∂P, a ≤ t) (z : ℂ) (hz : z.im < 0) :
    0 < (clampedResponse P z).im := by
  have hnorm (t : ℝ) : 0 < ‖(t:ℂ)+z‖ := by
    have h := Complex.abs_im_le_norm ((t:ℂ)+z)
    rw [Complex.add_im, Complex.ofReal_im, zero_add, abs_of_neg hz] at h
    exact (neg_pos.mpr hz).trans_le h
  have hInt : Integrable (fun t : ℝ => (t:ℂ)/((t:ℂ)+z)) P := by
    refine (integrable_const (1+‖z‖/(-z.im))).mono'
      ((Complex.continuous_ofReal.measurable.div (by fun_prop : Measurable (fun t : ℝ => (t:ℂ)+z))).aestronglyMeasurable) ?_
    filter_upwards [hP] with t ht
    have ht' := ha.trans_le ht
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']
    exact (div_le_iff₀ (hnorm t)).2 (clamped_ratio_bound z t hz ht'.le)
  have hIm : Integrable (fun t : ℝ => ((t:ℂ)/((t:ℂ)+z)).im) P :=
    Complex.imCLM.integrable_comp hInt
  have hstrict : ∀ᵐ t : ℝ ∂P, 0 < ((t:ℂ)/((t:ℂ)+z)).im := hP.mono (fun t ht => by
    have ht' := ha.trans_le ht
    have hh : 0 < Complex.normSq ((t:ℂ)+z) := by rw [Complex.normSq_eq_norm_sq]; exact pow_pos (hnorm t) 2
    rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.inv_im, Complex.add_im, Complex.ofReal_im, zero_add]
    exact mul_pos ht' (div_pos (neg_pos.mpr hz) hh))
  have hnn : 0 ≤ᵐ[P] fun t : ℝ => ((t:ℂ)/((t:ℂ)+z)).im := hstrict.mono (fun _ h => h.le)
  have hi := Complex.imCLM.integral_comp_comm hInt
  simp only [Complex.imCLM_apply] at hi
  rw [clampedResponse, ← hi]
  by_contra! hn
  have hzero : (∫ t : ℝ, ((t:ℂ)/((t:ℂ)+z)).im ∂P) = 0 :=
    le_antisymm hn (integral_nonneg_of_ae hnn)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hIm).1 hzero
  have hf : ∀ᵐ t ∂P, False := by
    filter_upwards [hae,hstrict] with t ht hp
    exact (ne_of_gt hp) ht
  obtain ⟨_, hfalse⟩ := hf.exists
  exact hfalse

#print axioms clamped_ratio_bound
#print axioms clamped_im_positive

end SAQG.Release.MetricContinuum
