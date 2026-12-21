import Release.Section33SignedJointPoisson

/-! A finite signed Cauchy density with uniform short-scale Lipschitz
control has a bounded real part and the actual joint real boundary.
There is no subtraction at infinity: the local constant is removed only
on the symmetric pole window, where its real Cauchy integral is zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter MeasureTheory Complex
open scoped Topology
namespace SAQG.Release.Section33
open SAQG.Release.LogDispersion SAQG.Release.PrincipalValue

private def cutoffDensity (f : ℝ→ℝ) (r s y : ℝ) : ℝ :=
    f y-constantCore s r (f s) y

private def regularReal (f : ℝ→ℝ) (r : ℝ) (z : ℂ) (y : ℝ) : ℝ :=
  cutoffDensity f r (-z.re) y * PrincipalValue.realKernel (-z.re) (-z.im) y

private theorem cutoffDensity_measurable (f : ℝ→ℝ) (hf : Measurable f) (r s : ℝ) :
    Measurable (cutoffDensity f r s) :=
  hf.sub (measurable_const.indicator (measurableSet_lt (by fun_prop) measurable_const))

private theorem core_vanishes (f : ℝ→ℝ) (r s e : ℝ) :
    (∫ y : ℝ,constantCore s r (f s) y * PrincipalValue.realKernel s e y)=0 := by
  let h := fun y : ℝ=>constantCore s r (f s) y * PrincipalValue.realKernel s e y
  have eq : (fun y : ℝ=>h (2*s-y)) = fun y=> -h y := by
    funext y
    have E : (2*s-y)-s = -(y-s) := by ring
    have C : constantCore s r (f s) (2*s-y)=constantCore s r (f s) y := by
      unfold constantCore
      have G : ((2*s-y)∈window s r) ↔ (y∈window s r) := by
        change |(2*s-y)-s|<r ↔ |y-s|<r
        rw [E,abs_neg]
      by_cases hy : y∈window s r
      · rw [indicator_of_mem (G.mpr hy),indicator_of_mem hy]
      · rw [indicator_of_notMem (fun hg=>hy (G.mp hg)),indicator_of_notMem hy]
    simp only [h,PrincipalValue.realKernel,C,E,neg_sq,neg_div,mul_neg]
  have H : (∫ y : ℝ,h (2*s-y))=∫ y : ℝ,h y := integral_sub_left_eq_self h volume (2*s)
  change (∫ y : ℝ,h y)=0
  rw [show (∫ y : ℝ,h (2*s-y)) = -(∫ y : ℝ,h y) by rw [eq,integral_neg]] at H
  linarith

theorem signed_real_regularized_exact (f : ℝ→ℝ) (hf : Measurable f) (r : ℝ)
    (hi : Integrable (fun y : ℝ=>f y/(1+|y|))) (z : ℂ) (hz : z∈Lower) :
    (signedComplexResolvent volume f z).re = ∫ y : ℝ,regularReal f r z y := by
  let s := -z.re
  let e := -z.im
  have e0 : 0<e := neg_pos.mpr hz
  have E (y : ℝ) : (y:ℂ)+z=Boundary.denominator s e y := by
    apply Complex.ext <;> simp [s,e,Boundary.denominator,Complex.mul_im,Complex.mul_re]
  unfold signedComplexResolvent
  simp_rw [E]
  have I := Boundary.resolvent_integrable f s e e0 hf hi
  have H := Complex.reCLM.integral_comp_comm I
  simp only [Complex.reCLM_apply] at H
  rw [←H]
  have equ (y : ℝ) : ((f y:ℂ)/Boundary.denominator s e y).re =
      f y*PrincipalValue.realKernel s e y := by
    simp [Boundary.denominator,PrincipalValue.realKernel,div_eq_mul_inv,Complex.mul_im,
      Complex.mul_re,Complex.inv_re,Complex.normSq_apply,pow_two]
  have her : Integrable (fun y : ℝ=>f y*PrincipalValue.realKernel s e y) :=
    (Complex.reCLM.integrable_comp I).congr (ae_of_all _ equ)
  have hcM : Measurable (constantCore s r (f s)) :=
    measurable_const.indicator (measurableSet_lt (by fun_prop) measurable_const)
  have hci : Integrable (constantCore s r (f s)) := by
    apply (integrable_indicator_iff (measurableSet_lt (by fun_prop) measurable_const)).mpr
    refine (integrableOn_const (s := Icc (s-r) (s+r)) (C := f s) (by simp)).mono_set ?_
    intro y hy
    have hh := abs_lt.mp (show |y-s|<r from hy)
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hcW : Integrable (fun y : ℝ=>constantCore s r (f s) y/(1+|y|)) := by
    refine hci.abs.mono' (hcM.div (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y=>?_ )
    simp only [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0≤1+|y|)]
    exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg y))
  have hcCR := Boundary.resolvent_integrable (constantCore s r (f s)) s e e0 hcM hcW
  have hcR : Integrable (fun y : ℝ=>constantCore s r (f s) y*PrincipalValue.realKernel s e y) := by
    refine (Complex.reCLM.integrable_comp hcCR).congr (ae_of_all _ fun _=>?_ )
    simp [Boundary.denominator,PrincipalValue.realKernel,div_eq_mul_inv,Complex.mul_im,
      Complex.mul_re,Complex.inv_re,Complex.normSq_apply,pow_two]
  simp_rw [equ]
  change (∫ y : ℝ,f y*PrincipalValue.realKernel s e y) =
    ∫ y : ℝ,(f y-constantCore s r (f s) y)*PrincipalValue.realKernel s e y
  simp_rw [sub_mul]
  rw [integral_sub her hcR,core_vanishes,sub_zero]

private theorem regularReal_bound (f : ℝ→ℝ) (r L : ℝ) (hr : 0<r)
    (hl : ∀ s y : ℝ, |y-s|<r → |f y-f s|≤L*|y-s|)
    (z : ℂ) (hz : z∈Lower) (y : ℝ) :
    ‖regularReal f r z y‖≤
      (window (-z.re) r).indicator (fun _=>L) y+r⁻¹*|f y| := by
  let s := -z.re
  let e := -z.im
  have e0 : 0<e := neg_pos.mpr hz
  have pos : 0<(y-s)^2+e^2 := by positivity
  have K : |PrincipalValue.realKernel s e y| = |y-s|/((y-s)^2+e^2) := by
    simp only [PrincipalValue.realKernel,abs_div,abs_of_pos pos]
  rw [show regularReal f r z y = cutoffDensity f r s y * PrincipalValue.realKernel s e y from rfl,
    Real.norm_eq_abs,abs_mul,K]
  by_cases hY : y∈window s r
  · rw [cutoffDensity,constantCore,indicator_of_mem hY,indicator_of_mem hY]
    calc
      _ ≤ (L*|y-s|)*(|y-s|/((y-s)^2+e^2)) :=
        mul_le_mul_of_nonneg_right (hl s y hY) (by positivity)
      _ ≤ L := by
        have L0 : 0≤L := by
          have H := hl s (s+r/2) (by rw [show s+r/2-s=r/2 by ring,abs_of_pos (by positivity)]; linarith)
          exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans H)
            (abs_pos.mpr (by linarith))
        rw [mul_assoc,←mul_div_assoc,abs_mul_abs_self,←pow_two]
        exact mul_le_of_le_one_right L0 ((div_le_one pos).2 (le_add_of_nonneg_right (sq_nonneg e)))
      _ ≤ L+r⁻¹*|f y| := le_add_of_nonneg_right (by positivity)
  · rw [cutoffDensity,constantCore,indicator_of_notMem hY,indicator_of_notMem hY,sub_zero,zero_add]
    have y0 : 0 < |y-s| := hr.trans_le (le_of_not_gt hY)
    have K' : |y-s|/((y-s)^2+e^2)≤r⁻¹ := by
      calc
        _ ≤ |y-s|/(y-s)^2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_ne_zero (abs_pos.mp y0))
          (le_add_of_nonneg_right (sq_nonneg _))
        _ = |y-s|⁻¹ := by rw [←sq_abs]; field_simp [y0.ne']
        _ ≤ _ := inv_anti₀ hr (le_of_not_gt hY)
    calc
      _ ≤ |f y| *r⁻¹ := mul_le_mul_of_nonneg_left K' (abs_nonneg _)
      _ = _ := mul_comm _ _

theorem signed_real_uniform_short_lipschitz (f : ℝ→ℝ) (r L : ℝ) (hr : 0<r)
    (hl : ∀ s y : ℝ, |y-s|<r → |f y-f s|≤L*|y-s|)
    (hf : Measurable f) (hi : Integrable f) :
    ∀ z∈Lower, |(signedComplexResolvent volume f z).re|≤
      2*r*L+r⁻¹*(∫ y : ℝ,|f y|) := by
  intro z hz
  have hW : Integrable (fun y : ℝ=>f y/(1+|y|)) := hi.abs.mono'
    (hf.div (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y=>by
      simp only [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0≤1+|y|)]
      exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg y)))
  rw [signed_real_regularized_exact f hf r hW z hz,←Real.norm_eq_abs]
  let J := window (-z.re) r
  have JW : J=Ioo (-z.re-r) (-z.re+r) := by
    ext y; change |y-(-z.re)|<r ↔ _; rw [abs_lt]; constructor <;> intro h <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have jI : Integrable (J.indicator (fun _=>L)) := by
    rw [JW,integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (isCompact_Icc.measure_lt_top.trans_le' (measure_mono Ioo_subset_Icc_self)).ne
  have kI : Integrable (fun y : ℝ=>r⁻¹*|f y|) := hi.abs.const_mul _
  have H := norm_integral_le_of_norm_le (jI.add kI)
    (ae_of_all _ (regularReal_bound f r L hr hl z hz))
  change ‖∫ y : ℝ,regularReal f r z y‖ ≤ ∫ y : ℝ,(J.indicator (fun _=>L) y+r⁻¹*|f y|) at H
  rw [integral_add jI kI,integral_const_mul,JW,integral_indicator measurableSet_Ioo,integral_const] at H
  simpa only [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,ENNReal.toReal_ofReal
    (show 0≤2*r by positivity),smul_eq_mul,
    show -z.re+r-(-z.re-r)=2*r by ring] using H

#print axioms signed_real_regularized_exact
#print axioms signed_real_uniform_short_lipschitz
end SAQG.Release.Section33
