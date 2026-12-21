import Release.MetricContinuum
import Release.Boundary
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Tactic

/-! Analytic uniqueness underlying the subtracted logarithm in rev:log.
Boundary continuity and a holomorphic continuation are stated explicitly.
No assertion about existence of a curved-space determinant or optical trace. -/
namespace SAQG.Release.LogDispersion
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology Real

abbrev Right : Set ℂ := {z | 0 < z.re}
abbrev Lower : Set ℂ := {z | z.im < 0}

private theorem exponent_modulus_le_one (F : ℂ → ℂ) (M q : ℝ) (hq : |q| ≤ 1)
    (hd : DiffContOnCl ℂ F Right) (hB : ∀ z ∈ Right, |(F z).im| ≤ M)
    (hAxis : ∀ t : ℝ, (F ((t:ℂ)*I)).im = 0) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp ((q:ℂ)*I*F z)‖ ≤ 1 := by
  let E := fun z : ℂ => Complex.exp ((q:ℂ)*I*F z)
  have hE : DiffContOnCl ℂ E Right := by
    have hMul : DiffContOnCl ℂ (fun w => ((q:ℂ)*I)*F w) Right :=
      ⟨hd.differentiableOn.const_mul _, hd.continuousOn.const_mul _⟩
    exact Complex.differentiable_exp.comp_diffContOnCl hMul
  have normForm (w : ℂ) : ‖E w‖ = Real.exp (-q*(F w).im) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hbound (w : ℂ) (hw : w ∈ Right) : ‖E w‖ ≤ Real.exp M := by
    rw [normForm]
    apply Real.exp_le_exp.mpr
    calc -q*(F w).im ≤ |-q*(F w).im| := le_abs_self _
      _ = |q| * |(F w).im| := by rw [abs_mul, abs_neg]
      _ ≤ 1*M := mul_le_mul hq (hB w hw) (abs_nonneg _) (by norm_num)
      _ = M := one_mul _
  have hbig : ∃ c < (2:ℝ), ∃ B,
      E =O[Bornology.cobounded ℂ ⊓ 𝓟 Right] (fun z => Real.exp (B * ‖z‖^c)) := by
    refine ⟨1, by norm_num, 0, Asymptotics.IsBigO.of_bound (Real.exp M) ?_⟩
    refine eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_)
    simpa using hbound w hw
  have hr : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ => ‖E t‖) :=
    isBoundedUnder_of_eventually_le (a := Real.exp M) (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact hbound t (by simpa [Right] using ht))
  have hnorm := PhragmenLindelof.right_half_plane_of_bounded_on_real hE hbig hr
    (fun t => by rw [normForm, hAxis, mul_zero, Real.exp_zero]) hz
  exact hnorm

private theorem real_on_closed_right (F : ℂ → ℂ) (M : ℝ)
    (hd : DiffContOnCl ℂ F Right) (hB : ∀ z ∈ Right, |(F z).im| ≤ M)
    (hAxis : ∀ t : ℝ, (F ((t:ℂ)*I)).im = 0) {z : ℂ} (hz : 0 ≤ z.re) :
    (F z).im = 0 := by
  have hplus := exponent_modulus_le_one F M 1 (by norm_num) hd hB hAxis hz
  have hminus := exponent_modulus_le_one F M (-1) (by norm_num) hd hB hAxis hz
  have hp : Real.exp (-(F z).im) ≤ 1 := by
    simpa [Complex.norm_exp, Complex.mul_re, Complex.mul_im] using hplus
  have hn : Real.exp ((F z).im) ≤ 1 := by
    simpa [Complex.norm_exp, Complex.mul_re, Complex.mul_im] using hminus
  have hp' := Real.exp_le_one_iff.mp hp
  have hn' := Real.exp_le_one_iff.mp hn
  linarith

private theorem right_boundary_unique (F : ℂ → ℂ) (M : ℝ)
    (hd : DiffContOnCl ℂ F Right) (hB : ∀ z ∈ Right, |(F z).im| ≤ M)
    (hAxis : ∀ t : ℝ, (F ((t:ℂ)*I)).im = 0) (hZero : F 0 = 0)
    (z : ℂ) (hz : 0 ≤ z.re) : F z = 0 := by
  let c := fun z : ℂ => (F z-I)/(F z+I)
  have hIm (w : ℂ) (hw : w ∈ closure Right) : (F w).im = 0 := by
    have hh : 0 ≤ w.re := by
      simpa only [Right, closure_setOfPred_lt_re, mem_ofPred_eq] using hw
    exact real_on_closed_right F M hd hB hAxis hh
  have hne (w : ℂ) (hw : w ∈ closure Right) : F w+I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [hIm w hw] at hi
  have hcD : DiffContOnCl ℂ c Right := by
    simpa [c, div_eq_mul_inv, smul_eq_mul] using
      (hd.sub_const I).smul ((hd.add_const I).inv hne)
  have hcN (w : ℂ) (hw : w ∈ closure Right) : ‖c w‖ = 1 := by
    have hs : Complex.normSq (F w-I) = Complex.normSq (F w+I) := by
      simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hIm w hw]
    have hN : ‖F w-I‖ = ‖F w+I‖ := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hs
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
    change ‖(F w-I)/(F w+I)‖ = 1
    rw [norm_div, hN, div_self (norm_ne_zero_iff.mpr (hne w hw))]
  have hi : (1:ℂ) ∈ Right := by norm_num [Right]
  have ho : IsOpen Right := isOpen_lt continuous_const Complex.continuous_re
  have hm : IsMaxOn (norm ∘ c) Right 1 := by
    intro w hw
    change ‖c w‖ ≤ ‖c 1‖
    rw [hcN w (subset_closure hw), hcN 1 (subset_closure hi)]
  have hEq := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_re_gt 0).isPreconnected ho hcD hi hm
  have hz' : z ∈ closure Right := by
    simpa only [Right, closure_setOfPred_lt_re, mem_ofPred_eq] using hz
  have hz0 : (0:ℂ) ∈ closure Right := by
    rw [Right, closure_setOfPred_lt_re]
    simp
  have he : c z = c 0 := (hEq hz').trans (hEq hz0).symm
  change (F z-I)/(F z+I) = (F 0-I)/(F 0+I) at he
  rw [hZero] at he
  simp [Complex.I_ne_zero] at he
  have hnum := (div_eq_iff (hne z hz')).mp he
  linear_combination (1/2 : ℂ)*hnum

/-- Any normalized analytic difference between the proposed and actual
lower-lip log, continuous up to the real line, whose imaginary part is
bounded and whose boundary values are real, is identically zero. This
derives the uniqueness step without assuming a Cauchy representation
of the very function being reconstructed. -/
theorem lower_boundary_unique (F : ℂ → ℂ) (M : ℝ)
    (hd : DiffContOnCl ℂ F Lower) (hB : ∀ z ∈ Lower, |(F z).im| ≤ M)
    (hAxis : ∀ t : ℝ, (F (t:ℂ)).im = 0) (hZero : F 0 = 0)
    (z : ℂ) (hz : z.im ≤ 0) : F z = 0 := by
  let R := fun w : ℂ => -I*w
  let G := F ∘ R
  have R_im (w : ℂ) : (R w).im = -w.re := by simp [R, Complex.mul_im]
  have hR : DiffContOnCl ℂ R Right :=
    ((differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).const_mul (-I)).diffContOnCl
  have hMaps : MapsTo R Right Lower := fun w hw => by
    change (R w).im < 0
    rw [R_im]
    exact neg_lt_zero.mpr hw
  have hG := hd.comp hR hMaps
  have hGB : ∀ w ∈ Right, |(G w).im| ≤ M := fun w hw => hB _ (hMaps hw)
  have hAxis' (t : ℝ) : (G ((t:ℂ)*I)).im = 0 := by
    have he : R ((t:ℂ)*I) = (t:ℂ) := by
      apply Complex.ext <;> simp [R, Complex.mul_re, Complex.mul_im]
    simpa [G, he] using hAxis t
  have hG0 : G 0 = 0 := by simpa [G, R] using hZero
  have hRe : 0 ≤ (I*z).re := by simpa [Complex.mul_re] using neg_nonneg.mpr hz
  have h := right_boundary_unique G M hG hGB hAxis' hG0 (I*z) hRe
  have hRz : R (I*z) = z := by
    simp [R, neg_mul, ← mul_assoc, Complex.I_mul_I]
  simpa [G, hRz] using h

#print axioms lower_boundary_unique

open MetricContinuum

noncomputable def lowerPoint (s ε : ℝ) : ℂ := -(s:ℂ) - (ε:ℂ)*I

noncomputable def phaseKernel (ξ : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (-z)*(ξ t:ℂ)/((t:ℂ)*((t:ℂ)+z))

noncomputable def phaseCauchy (ξ : ℝ → ℝ) (a : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi a, phaseKernel ξ z t

noncomputable def phaseExtended (ξ : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  (Ioi a).indicator ξ

/-- The subtracted kernel itself is Bochner integrable with only a bounded
phase and a positive gap. In particular, the two unsubtracted tails are
not separately assumed integrable. -/
theorem phase_cauchy_integrable (ξ : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hM : Measurable ξ) (hξ : ∀ t ≥ a, 0 ≤ ξ t ∧ ξ t ≤ 1) (z : ℂ) (hz : z ∈ Lower) :
    IntegrableOn (phaseKernel ξ z) (Ioi a) := by
  let C : ℝ := 1+‖z‖/(-z.im)
  have hz' : z.im < 0 := hz
  have hI : IntegrableOn (fun t : ℝ => t^(-2:ℝ)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha
  refine (hI.const_mul (‖z‖*C)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hM)).div (by fun_prop)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ ?_)
    intro t ht
    have ht0 : 0 < t := ha.trans ht
    have htd : 0 < ‖(t:ℂ)+z‖ := by
      have h := Complex.abs_im_le_norm ((t:ℂ)+z)
      rw [Complex.add_im, Complex.ofReal_im, zero_add, abs_of_neg hz'] at h
      exact (neg_pos.mpr hz').trans_le h
    have hb : t/‖(t:ℂ)+z‖ ≤ C :=
      (div_le_iff₀ htd).2 (clamped_ratio_bound z t hz' ht0.le)
    have hξt := hξ t ht.le
    change ‖phaseKernel ξ z t‖ ≤ ‖z‖*C*(t^(-2:ℝ))
    rw [phaseKernel, norm_div, norm_mul, norm_neg, norm_mul, Complex.norm_real (ξ t),
      Complex.norm_real t, Real.norm_eq_abs (ξ t), Real.norm_eq_abs t, abs_of_nonneg hξt.1,
      abs_of_pos ht0]
    calc ‖z‖*ξ t/(t*‖(t:ℂ)+z‖) ≤ ‖z‖/(t*‖(t:ℂ)+z‖) := by
           apply div_le_div_of_nonneg_right _ (by positivity)
           simpa only [mul_one] using mul_le_mul_of_nonneg_left hξt.2 (norm_nonneg z)
         _ = ‖z‖*(t/‖(t:ℂ)+z‖)/t^2 := by
           field_simp [ht0.ne', htd.ne']
         _ ≤ ‖z‖*C/t^2 := div_le_div_of_nonneg_right
           (mul_le_mul_of_nonneg_left hb (norm_nonneg z)) (by positivity)
         _ = _ := by rw [Real.rpow_neg ht0.le, Real.rpow_two, div_eq_mul_inv]

private theorem lowerPoint_im (s ε : ℝ) : (lowerPoint s ε).im = -ε := by
  simp [lowerPoint, Complex.mul_im]

private theorem phaseKernel_im (ξ : ℝ → ℝ) (s ε t : ℝ) (hε : 0 < ε) (ht : 0 < t) :
    (phaseKernel ξ (lowerPoint s ε) t).im = ξ t * Boundary.poisson s ε t := by
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hh : (t:ℂ)+lowerPoint s ε ≠ 0 := by
    intro hh
    have hi := congrArg Complex.im hh
    simp [lowerPoint_im, hε.ne'] at hi
  have hsplt : phaseKernel ξ (lowerPoint s ε) t =
      (ξ t:ℂ)/((t:ℂ)+lowerPoint s ε) - (ξ t:ℂ)/(t:ℂ) := by
    unfold phaseKernel
    field_simp [ht', hh]
    ring
  have hden : (t:ℂ)+lowerPoint s ε = Boundary.denominator s ε t := by
    apply Complex.ext <;> simp [lowerPoint, Boundary.denominator, Complex.mul_im, Complex.mul_re]
    ring
  rw [hsplt, hden, Complex.sub_im]
  simp [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.normSq_apply,
    Boundary.denominator, Complex.mul_re, Boundary.poisson, pow_two]

/-- The actual imaginary part of the subtracted integral is the normalized
Poisson kernel with the source's positive lower-lip orientation. -/
theorem phase_poisson_identity (ξ : ℝ → ℝ) (a s ε : ℝ) (ha : 0 < a) (hε : 0 < ε)
    (hm : Measurable ξ) (hξ : ∀ t ≥ a, 0 ≤ ξ t ∧ ξ t ≤ 1) :
    (phaseCauchy ξ a (lowerPoint s ε)).im =
      ∫ t : ℝ, phaseExtended ξ a t * Boundary.poisson s ε t := by
  have hz : lowerPoint s ε ∈ Lower := by
    change (lowerPoint s ε).im < 0
    rw [lowerPoint_im]
    exact neg_lt_zero.mpr hε
  have hi := Complex.imCLM.integral_comp_comm
    (phase_cauchy_integrable ξ a ha hm hξ (lowerPoint s ε) hz)
  simp only [Complex.imCLM_apply] at hi
  unfold phaseCauchy
  rw [← hi]
  calc (∫ t in Ioi a, (phaseKernel ξ (lowerPoint s ε) t).im) =
       ∫ t in Ioi a, ξ t*Boundary.poisson s ε t :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => phaseKernel_im ξ s ε t hε (ha.trans ht))
    _ = _ := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      exact ae_of_all _ fun t => by by_cases ht : t ∈ Ioi a <;> simp [phaseExtended, ht]

private theorem poisson_mass (s ε : ℝ) (hε : 0 < ε) :
    (∫ t : ℝ, Boundary.poisson s ε t) = Real.pi := by
  have h := ProbabilityTheory.integral_cauchyPDFReal_eq_one 0 (γ := 1) (by norm_num)
  simp only [ProbabilityTheory.cauchyPDFReal, NNReal.coe_one, mul_one, sub_zero, one_pow,
    integral_const_mul] at h
  have hC : (∫ u : ℝ, (1+u^2)⁻¹) = Real.pi := by
    simpa only [add_comm (1 : ℝ)] using
      ((inv_mul_eq_iff_eq_mul₀ Real.pi_ne_zero).mp h |>.trans (mul_one _))
  have hv := Boundary.poisson_scale (fun _ => 1) s ε hε
  simp only [one_mul] at hv
  exact hv.trans hC

private theorem phase_extended_bounds (ξ : ℝ → ℝ) (a : ℝ)
    (hξ : ∀ t ≥ a, 0 ≤ ξ t ∧ ξ t ≤ 1) (t : ℝ) :
    0 ≤ phaseExtended ξ a t ∧ phaseExtended ξ a t ≤ 1 := by
  by_cases ht : t ∈ Ioi a
  · simpa [phaseExtended, ht] using hξ t ht.le
  · simp [phaseExtended, ht]

theorem phase_poisson_limit (ξ : ℝ → ℝ) (a s : ℝ) (ha : 0 < a)
    (hm : Measurable ξ) (hξ : ∀ t ≥ a, 0 ≤ ξ t ∧ ξ t ≤ 1)
    (hcont : ContinuousAt (phaseExtended ξ a) s) :
    Tendsto (fun ε : ℝ => (phaseCauchy ξ a (lowerPoint s ε)).im) (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi*phaseExtended ξ a s)) := by
  have hbounded (t : ℝ) : |phaseExtended ξ a t| ≤ 1 := by
    obtain ⟨ht0,ht1⟩ := phase_extended_bounds ξ a hξ t
    rwa [abs_of_nonneg ht0]
  apply (Boundary.poisson_tendsto (phaseExtended ξ a) s 1 hbounded
    (hm.indicator measurableSet_Ioi) hcont).congr'
  filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin] with ε hε
  exact (phase_poisson_identity ξ a s ε ha hε hm hξ).symm

/-- Bounded positive spectral phase implies the imaginary part of the
analytic reconstruction has the same range [0,π] as the principal log
of the clamped response. -/
theorem phase_cauchy_im_bounds (ξ : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hm : Measurable ξ) (hξ : ∀ t ≥ a, 0 ≤ ξ t ∧ ξ t ≤ 1) (z : ℂ) (hz : z ∈ Lower) :
    0 ≤ (phaseCauchy ξ a z).im ∧ (phaseCauchy ξ a z).im ≤ Real.pi := by
  have hε : 0 < -z.im := neg_pos.mpr hz
  have hZ : lowerPoint (-z.re) (-z.im) = z := by
    apply Complex.ext <;> simp [lowerPoint]
  rw [← hZ, phase_poisson_identity ξ a (-z.re) (-z.im) ha hε hm hξ]
  let k := Boundary.poisson (-z.re) (-z.im)
  have hk (t : ℝ) : 0 ≤ k t := by dsimp [k, Boundary.poisson]; positivity
  have hmass : (∫ t : ℝ, k t) = Real.pi := poisson_mass (-z.re) (-z.im) hε
  have hki : Integrable k := Integrable.of_integral_ne_zero (by rw [hmass]; exact Real.pi_ne_zero)
  have hfi : Integrable (fun t => phaseExtended ξ a t * k t) := by
    refine hki.mono' (((hm.indicator measurableSet_Ioi).mul (by unfold k Boundary.poisson; fun_prop)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun t => ?_
    have hn := phase_extended_bounds ξ a hξ t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn.1 (hk t))]
    exact mul_le_of_le_one_left (hk t) hn.2
  refine ⟨integral_nonneg (fun t => mul_nonneg (phase_extended_bounds ξ a hξ t).1 (hk t)), ?_⟩
  rw [← hmass]
  exact integral_mono hfi hki (fun t => mul_le_of_le_one_left (hk t) (phase_extended_bounds ξ a hξ t).2)

theorem phase_cauchy_zero (ξ : ℝ → ℝ) (a : ℝ) : phaseCauchy ξ a 0 = 0 := by
  simp [phaseCauchy, phaseKernel]

/-- A checked association between any proposed lower-lip field and the
actual clamped probability transform. In particular, the threshold type
from MetricContinuum must be applied to such a field, not an unrelated
profile of the same leading power. -/
def ClampedBoundaryValues (P : Measure ℝ) (Hlip : ℝ → ℂ) : Prop :=
  ∀ s : ℝ, Tendsto (fun ε : ℝ => clampedResponse P (lowerPoint s ε))
    (𝓝[>] (0:ℝ)) (𝓝 (Hlip s))

/-- A checked source-level boundary obligation: the spectral phase is
the lower-lip imaginary principal logarithm of the actual clamped
probability transform, including the zero extension below threshold. -/
def ClampedLogBoundaryLaw (P : Measure ℝ) (ξ : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ s : ℝ, Tendsto (fun ε : ℝ => (Complex.log (clampedResponse P (lowerPoint s ε))).im)
    (𝓝[>] (0:ℝ)) (𝓝 (Real.pi * phaseExtended ξ a s))

/-- The precise first equality of rev:log on the lower half-plane. -/
def SubtractedLogLaw (P : Measure ℝ) (ξ : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ z ∈ Lower, Complex.log (clampedResponse P z) = phaseCauchy ξ a z

private theorem lowerPoint_boundary (s : ℝ) :
    Tendsto (lowerPoint s) (𝓝[>] (0:ℝ)) (𝓝[closure Lower] (-(s:ℂ))) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : ContinuousWithinAt (lowerPoint s) (Ioi 0) 0 :=
      (show ContinuousAt (lowerPoint s) 0 by unfold lowerPoint; fun_prop).continuousWithinAt
    simpa [ContinuousWithinAt, lowerPoint] using h
  · filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin] with ε hε
    apply subset_closure
    change (lowerPoint s ε).im < 0
    rw [lowerPoint_im]
    exact neg_lt_zero.mpr hε

/-- Derivation of the subtracted logarithm, given the actual lower-lip
phase and the explicitly normalized holomorphic difference extending
continuously to the closed half-plane. The phase reconstruction and all
bounds come from the two positive measures/kernels, not an assumed
dispersion identity. The analytic extension/matching of the difference is
the remaining physical/analytic premise for a concrete spectral model. -/
theorem subtracted_log_dispersion (P : Measure ℝ) [IsProbabilityMeasure P]
    (ξ : ℝ → ℝ) (a : ℝ) (ha : 0 < a) (hP : ∀ᵐ t ∂P, a ≤ t)
    (hm : Measurable ξ) (hξ : ∀ t ≥ a, 0 ≤ ξ t ∧ ξ t ≤ 1)
    (hc : Continuous (phaseExtended ξ a)) (hlip : ClampedLogBoundaryLaw P ξ a)
    (G : ℂ → ℂ) (hG : DiffContOnCl ℂ G Lower)
    (hGmatch : ∀ z ∈ Lower, G z = Complex.log (clampedResponse P z)-phaseCauchy ξ a z)
    (hGzero : G 0 = Complex.log (clampedResponse P 0)-phaseCauchy ξ a 0) :
    SubtractedLogLaw P ξ a := by
  have h0 : G 0 = 0 := by rw [hGzero, clamped_at_zero P a ha hP, phase_cauchy_zero, Complex.log_one, sub_zero]
  have hB (z : ℂ) (hz : z ∈ Lower) : |(G z).im| ≤ Real.pi := by
    rw [hGmatch z hz, Complex.sub_im, Complex.log_im]
    have hH := clamped_im_positive P a ha hP z hz
    have hArg := Complex.arg_nonneg_iff.2 hH.le
    have hπ := Complex.arg_le_pi (clampedResponse P z)
    obtain ⟨h0,hπ'⟩ := phase_cauchy_im_bounds ξ a ha hm hξ z hz
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hAxis (t : ℝ) : (G (t:ℂ)).im = 0 := by
    have hcenter : -((-t:ℝ):ℂ) ∈ closure Lower := by
      rw [Lower, closure_setOfPred_im_lt]
      simp
    have h1 := ((hG.continuousOn _ hcenter).tendsto.comp (lowerPoint_boundary (-t)))
    have h2 := (Complex.continuous_im.continuousAt.tendsto.comp h1)
    have h3 := (hlip (-t)).sub (phase_poisson_limit ξ a (-t) ha hm hξ hc.continuousAt)
    have h4 : Tendsto (fun ε : ℝ => (G (lowerPoint (-t) ε)).im) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      rw [sub_self] at h3
      apply h3.congr'
      filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin] with ε hε
      have hZ : lowerPoint (-t) ε ∈ Lower := by
        change (lowerPoint (-t) ε).im < 0
        rw [lowerPoint_im]
        exact neg_lt_zero.mpr hε
      rw [hGmatch _ hZ, Complex.sub_im]
    have : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    simpa [Function.comp_def] using tendsto_nhds_unique h2 h4
  intro z hz
  have hzero := lower_boundary_unique G Real.pi hG hB hAxis h0 z hz.le
  exact sub_eq_zero.mp ((hGmatch z hz).symm.trans hzero)

#print axioms phase_cauchy_integrable
#print axioms phase_poisson_identity
#print axioms phase_poisson_limit
#print axioms phase_cauchy_im_bounds
#print axioms phase_cauchy_zero
#print axioms subtracted_log_dispersion

end SAQG.Release.LogDispersion
