import Dynamics.PressureExposureMoments
import Dynamics.PressureGapExpansion

/-! Actual normalized double exposure integral in the fixed held-gap
comparison of §25, with exact polynomial/rate remainder rather than a
series premised as an identification of its measured derivative. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace SAQG.Full.Dynamics.PressureLineMoments
open SAQG.Full.Dynamics.ComplianceCone
open SAQG.Full.Dynamics.PressureGapExpansion

private instance : IsProbabilityMeasure normalizedRectExposure := by
  unfold normalizedRectExposure
  infer_instance

private theorem exposure_shift_range (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    ∀ᵐ q ∂normalizedRectExposure, 0≤shiftReadout a b q ∧ shiftReadout a b q≤a+b := by
  have h : ∀ᵐ t ∂feynmanExposure, t∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  unfold normalizedRectExposure
  apply (Measure.ae_prod_iff_ae_ae ?_).2
  · filter_upwards [h] with u hu
    filter_upwards [h] with v hv
    unfold shiftReadout
    change 0≤a*u+b*v ∧ a*u+b*v≤a+b
    exact ⟨add_nonneg (mul_nonneg ha hu.1.le) (mul_nonneg hb hv.1.le),
      by linarith [mul_le_mul_of_nonneg_left hu.2 ha, mul_le_mul_of_nonneg_left hv.2 hb]⟩
  · have hm : Measurable (shiftReadout a b) := by unfold shiftReadout; fun_prop
    exact (measurableSet_le (measurable_const : Measurable (fun _ : ℝ×ℝ => (0:ℝ))) hm).inter
      (measurableSet_le hm (measurable_const : Measurable (fun _ : ℝ×ℝ => a+b)))

private theorem exposure_shift_pow_integrable (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (n : ℕ) :
    Integrable (fun q => (shiftReadout a b q)^n) normalizedRectExposure := by
  refine (integrable_const ((a+b)^n)).mono'
    (show Measurable (fun q => (shiftReadout a b q)^n) by unfold shiftReadout; fun_prop).aestronglyMeasurable ?_
  filter_upwards [exposure_shift_range a b ha hb] with q hq
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hq.1 _)]
  exact pow_le_pow_left₀ hq.1 hq.2 _

private theorem exposure_quad_integral (a b c₀ c₁ c₂ : ℝ) (ha : 0≤a) (hb : 0≤b) :
    (∫ q, c₀+c₁*shiftReadout a b q+c₂*(shiftReadout a b q)^2 ∂normalizedRectExposure) =
      c₀+c₁*((a+b)/2)+c₂*((a^2+b^2)/3+a*b/2) := by
  have H₁ : Integrable (fun q => shiftReadout a b q) normalizedRectExposure := by
    simpa using exposure_shift_pow_integrable a b ha hb 1
  have H₂ := exposure_shift_pow_integrable a b ha hb 2
  have hAdd := integral_add ((integrable_const c₀).add (H₁.const_mul c₁)) (H₂.const_mul c₂)
  have hAdd' := integral_add (integrable_const c₀) (H₁.const_mul c₁)
  simp only [Pi.add_apply] at hAdd hAdd'
  rw [hAdd,hAdd',integral_const_mul,integral_const_mul,
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
    normalized_shift_first,normalized_shift_second]

def actualPhaseOne (y a b ε : ℝ) :=
  ∫ q, (y+ε*shiftReadout a b q)⁻¹ ∂normalizedRectExposure

def actualPhaseTwo (y a b ε : ℝ) :=
  ∫ q, (y+ε*shiftReadout a b q)⁻¹^2 ∂normalizedRectExposure

theorem actual_phase_one_remainder (y a b ε : ℝ) (hy : 0<y) (ha : 0≤a) (hb : 0≤b) (he : 0≤ε) :
    |actualPhaseOne y a b ε -
      scalarSeriesOne y ((a+b)/2) ((a^2+b^2)/3+a*b/2) ε| ≤
      (ε*(a+b))^3/y^4 := by
  let R := shiftReadout a b
  let f := fun q => 1/y+(-ε/y^2)*R q+(ε^2/y^3)*(R q)^2
  let rem := fun q => (-(ε*R q))^3/(y^3*(y+ε*R q))
  have hF₁ : Integrable (fun q => R q) normalizedRectExposure := by
    simpa [R] using exposure_shift_pow_integrable a b ha hb 1
  have hF₂ := exposure_shift_pow_integrable a b ha hb 2
  have hFi : Integrable f normalizedRectExposure :=
    ((integrable_const _).add (hF₁.const_mul _)).add (hF₂.const_mul _)
  have hR : ∀ᵐ q ∂normalizedRectExposure, ‖rem q‖ ≤ (ε*(a+b))^3/y^4 := by
    filter_upwards [exposure_shift_range a b ha hb] with q hq
    change 0 ≤ R q ∧ R q ≤ a+b at hq
    have ht : 0≤ε*R q := mul_nonneg he hq.1
    have hd : 0 < y^3*(y+ε*R q) := by positivity
    unfold rem
    rw [Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_of_nonneg ht,abs_of_pos hd]
    apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht
      (mul_le_mul_of_nonneg_left hq.2 he) _) hd.le).trans
    apply div_le_div_of_nonneg_left (by positivity) (pow_pos hy _)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hRi : Integrable rem normalizedRectExposure :=
    (integrable_const ((ε*(a+b))^3/y^4)).mono'
      (show Measurable rem by unfold rem R shiftReadout; fun_prop).aestronglyMeasurable hR
  have Hreal : (fun q => (y+ε*R q)⁻¹) =ᵐ[normalizedRectExposure] fun q => f q+rem q := by
    filter_upwards [exposure_shift_range a b ha hb] with q hq
    change (y+ε*R q)⁻¹ = f q+rem q
    rw [inverse_shift_finite_series y (ε*R q) hy (mul_nonneg he hq.1) 3]
    unfold f rem
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    field_simp [hy.ne']
    <;> ring
  have hFiEq : (∫ q, f q ∂normalizedRectExposure) =
    scalarSeriesOne y ((a+b)/2) ((a^2+b^2)/3+a*b/2) ε := by
    unfold f R scalarSeriesOne
    rw [exposure_quad_integral a b _ _ _ ha hb]
    ring
  unfold actualPhaseOne
  change |(∫ q, (y+ε*R q)⁻¹ ∂normalizedRectExposure) -
    scalarSeriesOne y ((a+b)/2) ((a^2+b^2)/3+a*b/2) ε| ≤ _
  rw [integral_congr_ae Hreal,integral_add hFi hRi,hFiEq,add_sub_cancel_left]
  have H := integral_mono_ae hRi.norm (integrable_const ((ε*(a+b))^3/y^4)) hR
  rw [integral_const,MeasureTheory.Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at H
  exact (norm_integral_le_integral_norm rem).trans H

theorem actual_phase_two_remainder (y a b ε : ℝ) (hy : 0<y) (ha : 0≤a) (hb : 0≤b) (he : 0≤ε) :
    |actualPhaseTwo y a b ε -
      scalarSeriesTwo y ((a+b)/2) ((a^2+b^2)/3+a*b/2) ε| ≤
      4*(ε*(a+b))^3/y^5 := by
  let R := shiftReadout a b
  let f := fun q => 1/y^2+(-2*ε/y^3)*R q+(3*ε^2/y^4)*(R q)^2
  let rem := fun q => (ε*R q)^3*(4*y+3*(ε*R q))/(y^4*(y+ε*R q)^2)
  have hF₁ : Integrable (fun q => R q) normalizedRectExposure := by
    simpa [R] using exposure_shift_pow_integrable a b ha hb 1
  have hF₂ := exposure_shift_pow_integrable a b ha hb 2
  have hFi : Integrable f normalizedRectExposure :=
    ((integrable_const _).add (hF₁.const_mul _)).add (hF₂.const_mul _)
  have hR : ∀ᵐ q ∂normalizedRectExposure, ‖rem q‖ ≤ 4*(ε*(a+b))^3/y^5 := by
    filter_upwards [exposure_shift_range a b ha hb] with q hq
    change 0 ≤ R q ∧ R q ≤ a+b at hq
    have ht : 0≤ε*R q := mul_nonneg he hq.1
    have hbnd := inverse_square_remainder_bound y (ε*R q) hy ht
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤rem q from hbnd.1)]
    apply hbnd.2.trans
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ)≤4)) (by positivity)
    exact pow_le_pow_left₀ ht (mul_le_mul_of_nonneg_left hq.2 he) _
  have hRi : Integrable rem normalizedRectExposure :=
    (integrable_const (4*(ε*(a+b))^3/y^5)).mono'
      (show Measurable rem by unfold rem R shiftReadout; fun_prop).aestronglyMeasurable hR
  have Hreal : (fun q => (y+ε*R q)⁻¹^2) =ᵐ[normalizedRectExposure] fun q => f q-rem q := by
    filter_upwards [exposure_shift_range a b ha hb] with q hq
    change (y+ε*R q)⁻¹^2 = f q-rem q
    rw [inverse_square_second_exact y (ε*R q) hy (mul_nonneg he hq.1)]
    unfold f rem
    ring
  have hFiEq : (∫ q, f q ∂normalizedRectExposure) =
    scalarSeriesTwo y ((a+b)/2) ((a^2+b^2)/3+a*b/2) ε := by
    unfold f R scalarSeriesTwo
    rw [exposure_quad_integral a b _ _ _ ha hb]
    ring
  unfold actualPhaseTwo
  change |(∫ q, (y+ε*R q)⁻¹^2 ∂normalizedRectExposure) -
    scalarSeriesTwo y ((a+b)/2) ((a^2+b^2)/3+a*b/2) ε| ≤ _
  rw [integral_congr_ae Hreal,integral_sub hFi hRi,hFiEq,sub_right_comm,sub_self,zero_sub,abs_neg]
  have H := integral_mono_ae hRi.norm (integrable_const (4*(ε*(a+b))^3/y^5)) hR
  rw [integral_const,MeasureTheory.Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at H
  exact (norm_integral_le_integral_norm rem).trans H

#print axioms actual_phase_one_remainder
#print axioms actual_phase_two_remainder
end SAQG.Full.Dynamics.PressureLineMoments
