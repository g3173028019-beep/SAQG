import Foundation.ContactAnalysis
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The positive physical gap in the manuscript's binding kernel.
The analytic derivative is taken through the full improper integral.
The spectral characterization and differentiable branch existence
remain separate hypotheses. -/

set_option autoImplicit false
namespace SAQG.Foundation.ContactAnalysis
open MeasureTheory Filter Set

theorem firstMoment_exponential_integrable {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun t => t*Real.exp (-d*t)) (Ioi (0:ℝ)) := by
  let c : ℝ := d/2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ((exp_neg_integrableOn_Ioi 0 hc).const_mul c⁻¹).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  have ht' : 0 < t := ht
  have htbd : t ≤ Real.exp (c*t)/c := by
    apply (le_div_iff₀ hc).mpr
    linarith [Real.add_one_le_exp (c*t)]
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos ht' (Real.exp_pos _))]
  calc
    _ ≤ (Real.exp (c*t)/c) * Real.exp (-d*t) := mul_le_mul_of_nonneg_right htbd (Real.exp_pos _).le
    _ = _ := by
      change (Real.exp (c*t)/c) * Real.exp (-d*t) = c⁻¹*Real.exp (-c*t)
      rw [div_eq_mul_inv]
      calc
        _ = c⁻¹*(Real.exp (c*t)*Real.exp (-d*t)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; dsimp [c]; ring

noncomputable def gapSlopeIntegrand (b s w t : ℝ) :=
  -(t * weight b s w t)

theorem gapSlope_integrable {b s w : ℝ} (hb : 0 < b) (hs : 0 ≤ s) :
    IntegrableOn (gapSlopeIntegrand b s w) (Ioi 0) := by
  refine (firstMoment_exponential_integrable hb).mono' ?_ ?_
  · exact (continuous_id.mul (weight_continuous b s w)).neg.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have ht' : 0 < t := ht
    have hw : 0 ≤ slipFactor w t := by
      exact div_nonneg (sub_nonneg.mpr (sech_le_one _)) (by positivity)
    have he : Real.exp (-(s*slipFactor w t)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hs hw))
    have hweight : weight b s w t ≤ Real.exp (-b*t) := by
      unfold weight
      calc
        _ ≤ (Real.exp (-b*t)*sech t)*1 := mul_le_mul_of_nonneg_left he
          (mul_nonneg (Real.exp_pos _).le (sech_pos _).le)
        _ ≤ _ := by rw [mul_one]; exact mul_le_of_le_one_right (Real.exp_pos _).le (sech_le_one _)
    unfold gapSlopeIntegrand
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg ht'.le (weight_pos ..).le)]
    exact mul_le_mul_of_nonneg_left hweight ht'.le

theorem overlap_deriv_gap {b s w : ℝ} (hb : 0 < b) (hs : 0 ≤ s) :
    HasDerivAt (fun p => overlapIntegral p s w)
      (∫ t in Ioi (0:ℝ), gapSlopeIntegrand b s w t) b := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let d : ℝ := b/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hp : b ∈ Ioi d := by dsimp [d]; change b/2 < b; linarith
  have hm : Continuous (gapSlopeIntegrand b s w) :=
    (continuous_id.mul (weight_continuous b s w)).neg
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun p => weight p s w) (F' := fun p => gapSlopeIntegrand p s w)
    (s := Ioi d) (Ioi_mem_nhds hp)
    (Eventually.of_forall (fun p => (weight_continuous p s w).aestronglyMeasurable))
    (weight_integrable hb hs) hm.aestronglyMeasurable ?_
    (firstMoment_exponential_integrable hd) ?_).2
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    intro p hp
    have ht' : 0 < t := ht
    unfold gapSlopeIntegrand weight
    have hsf : 0 ≤ slipFactor w t :=
      div_nonneg (sub_nonneg.mpr (sech_le_one _)) (by positivity)
    have hs' : Real.exp (-(s*slipFactor w t)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hs hsf))
    have ht'' : Real.exp (-p*t) ≤ Real.exp (-d*t) := by
      apply Real.exp_le_exp.mpr
      have hp' : d < p := hp
      nlinarith
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg ht'.le (mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (sech_pos _).le) (Real.exp_pos _).le))]
    apply mul_le_mul_of_nonneg_left _ ht'.le
    calc
      _ ≤ (Real.exp (-p*t)*sech t)*1 := mul_le_mul_of_nonneg_left hs'
        (mul_nonneg (Real.exp_pos _).le (sech_pos _).le)
      _ ≤ Real.exp (-p*t) := by rw [mul_one]; exact mul_le_of_le_one_right (Real.exp_pos _).le (sech_le_one _)
      _ ≤ _ := ht''
  · filter_upwards with t
    intro p _
    have hlin : HasDerivAt (fun x : ℝ => -x*t) (-t) p := by
      convert (hasDerivAt_id p).mul_const (-t) using 1 <;> simp [neg_mul, mul_neg]
    convert (hlin.exp.mul_const (sech t)).mul_const (Real.exp (-(s*slipFactor w t))) using 1
    · rfl
    · unfold gapSlopeIntegrand weight; ring

theorem gapSlope_integral_neg {b s w : ℝ} (hb : 0 < b) (hs : 0 ≤ s) :
    (∫ t in Ioi (0:ℝ), gapSlopeIntegrand b s w t) < 0 := by
  simpa using strict_integral_of_pointwise (gapSlope_integrable hb hs)
    (integrable_zero _ _ _) (fun t ht => neg_lt_zero.mpr (mul_pos ht (weight_pos ..)))

noncomputable def physicalGapKernel (lam d s w : ℝ) :=
  bindingKernel lam (Real.sqrt (d/lam)) s w

/-- The real derivative with respect to the physical binding gap δ is
strictly negative, not just monotone in the Laplace parameter b. -/
theorem binding_deriv_physical_gap_neg {lam d s w : ℝ}
    (hl : 0 < lam) (hd : 0 < d) (hs : 0 ≤ s) :
    ∃ db < 0, HasDerivAt (fun z => physicalGapKernel lam z s w) db d := by
  let b := Real.sqrt (d/lam)
  have hb : 0 < b := Real.sqrt_pos.2 (div_pos hd hl)
  let ib : ℝ := ∫ t in Ioi (0:ℝ), gapSlopeIntegrand b s w t
  have hI : HasDerivAt (fun x => overlapIntegral x s w) ib b := overlap_deriv_gap hb hs
  have hn : HasDerivAt (fun x : ℝ => lam*x) lam b := by simpa using (hasDerivAt_id b).const_mul lam
  have hK := hI.div hn (mul_pos hl hb).ne'
  have hg : HasDerivAt (fun z : ℝ => Real.sqrt (z/lam))
      ((1/(2*b))*(1/lam)) d := by
    have hc := (Real.hasDerivAt_sqrt (div_pos hd hl).ne').comp d ((hasDerivAt_id d).div_const lam)
    simpa only [Function.comp_def, id_eq, b] using hc
  have hf := hK.comp d hg
  refine ⟨_, ?_, hf⟩
  have hib : ib < 0 := gapSlope_integral_neg hb hs
  have hi : 0 < overlapIntegral b s w := overlap_pos hb hs
  have hh : ib*(lam*b) - overlapIntegral b s w*lam < 0 := by
    exact sub_neg.mpr (lt_trans (mul_neg_of_neg_of_pos hib (mul_pos hl hb)) (mul_pos hi hl))
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hh (by positivity)) (by positivity)

/-- Differentiating the scalar spectral equation relates a differentiable
root branch to the true partial derivative just obtained. The chain
right hand side is supplied as the derivative of the product, not an
existence assumption for the root. -/
theorem root_J_slope (J F Fδ dJ : ℝ) (hJ : 0 < J) (hδ : Fδ < 0)
    (root : J*F = 1) (droot : F + J*Fδ*dJ = 0) :
    dJ = 1/(J^2*(-Fδ)) ∧ 0 < dJ := by
  have hden : 0 < J^2*(-Fδ) := mul_pos (pow_pos hJ 2) (neg_pos.mpr hδ)
  have h : dJ = 1/(J^2*(-Fδ)) := by
    apply (eq_div_iff hden.ne').2
    calc
      dJ*(J^2*(-Fδ)) = J*(-(J*Fδ*dJ)) := by ring
      _ = J*F := by
        have he : -(J*Fδ*dJ)=F := by linarith
        rw [he]
      _ = _ := root
  refine ⟨h, ?_⟩
  rw [h]
  exact div_pos zero_lt_one hden

end SAQG.Foundation.ContactAnalysis
