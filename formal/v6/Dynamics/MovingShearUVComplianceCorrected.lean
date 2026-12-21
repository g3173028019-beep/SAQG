import Dynamics.MovingShearNuFirstTail
import Dynamics.MovingShearUVResidualAverage

/-! Uniform corrected UV upper estimate for the same compliance ν,
then its exact original rectangular exposure. Large loads are
controlled by the true first tail moment, not discarded. -/
namespace SAQG.Full.Dynamics.MovingShearUVComplianceCorrected
open SAQG.Quantum MeasureTheory Set
open MovingShearComplianceTail MovingShearNuBase MovingShearNuFirstMean
open MovingShearUVResidual MovingShearUVResidualBounds MovingShearUVResidualAverage
open MovingShearUVMeasuredDifference
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι]

def correctedCompliance (R y : ℝ) : ℝ := complianceLogResidual R y+2*y/R

theorem correctedCompliance_measurable (R : ℝ) : Measurable (correctedCompliance R) :=
    (complianceLogResidual_measurable R).add
      (show Measurable (fun y : ℝ=>2*y/R) by fun_prop)

theorem original_nu_truncated_square_integrable (S : SpectralPort ι)
    (δ U : ℝ) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    IntegrableOn (fun y : ℝ=>y^2) (Iic U) (actualNu S δ hd hg) := by
  let ν := actualNu S δ hd hg
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  refine (integrable_const (U^2)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic,
    ae_restrict_of_ae (original_nu_ae_occupied S δ hd hg)] with y hy hYe
  rw [Real.norm_of_nonneg (sq_nonneg y)]
  exact pow_le_pow_left₀ (hd.le.trans ((compliance_delta_floor S δ hd hg).trans hYe)) hy 2

theorem original_conditional_compliance_corrected_upper (S : SpectralPort ι)
    (δ c R : ℝ) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (hc : 0≤c) (hR : 1≤R) (hCR : 8*c<R)
    (tailMass : (actualNu S δ hd hg).real (Ioi (R/8))≤2*variance S/(R/8)^2)
    (tailMean : (∫ y in Ioi (R/8), y ∂actualNu S δ hd hg)≤4*variance S/(R/8)) :
    (∫ y, correctedCompliance R (y+c) ∂actualNu S δ hd hg) ≤
      (-3*(∫ y in Iic (R/8), y^2 ∂actualNu S δ hd hg)+144*variance S)/R^2 := by
  let ν := actualNu S δ hd hg
  let U := R/8
  let V := variance S
  let f := fun y : ℝ => y+c
  let low := fun y : ℝ => -(3/R^2)*y^2
  let high := fun y : ℝ => (3/R)*f y
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  have R0 : 0<R := zero_lt_one.trans_le hR
  have U0 : 0<U := by unfold U; positivity
  have CU : c≤U := by unfold U; linarith
  have IY : Integrable (fun y : ℝ=>y) ν := (original_measured_nu_first_mean S δ hd hg).1
  have IF : Integrable f ν := IY.add (integrable_const c)
  have AE : ∀ᵐ y ∂ν, δ≤y :=
    (original_nu_ae_occupied S δ hd hg).mono fun _ a => (compliance_delta_floor S δ hd hg).trans a
  have LI : Integrable (fun y=>correctedCompliance R (f y)) ν := by
    have L : Integrable (fun y=>complianceLogResidual R (f y)) ν := by
      refine ((integrable_const (Real.log 4+|Real.log δ|)).add IF).mono'
        ((complianceLogResidual_measurable R).comp (measurable_id.add_const c)).aestronglyMeasurable ?_
      filter_upwards [AE] with y hy
      change ‖complianceLogResidual R (f y)‖≤Real.log 4+|Real.log δ|+f y
      rw [Real.norm_eq_abs]
      exact original_compliance_residual_first_moment_dominates δ (f y) R hd
        (by unfold f; linarith) hR
    exact L.add ((IF.const_mul 2).div_const R)
  have IL : Integrable ((Iic U).indicator low) ν :=
    (integrable_indicator_iff measurableSet_Iic).2
      ((original_nu_truncated_square_integrable S δ U hd hg).const_mul (-(3/R^2)))
  have IH : Integrable ((Ioi U).indicator high) ν :=
    (integrable_indicator_iff measurableSet_Ioi).2 ((IF.const_mul (3/R)).integrableOn)
  have M := integral_mono_ae LI (IL.add IH) (show
      (fun y=>correctedCompliance R (f y)) ≤ᵐ[ν]
        fun y => (Iic U).indicator low y+(Ioi U).indicator high y from by
    filter_upwards [AE] with y hy
    have Y : 0<y := hd.trans_le hy
    have P : 0<f y := by unfold f; linarith
    by_cases h : y≤U
    · rw [indicator_of_mem (mem_Iic.mpr h),indicator_of_notMem (show y∉Ioi U from not_lt_of_ge h),add_zero]
      have K : 4*f y<R := by unfold f U at *; linarith
      have G := original_compliance_cutoff_residual_upper (f y) R P K
      have A := pow_le_pow_left₀ Y.le (show y≤f y by unfold f; linarith) 2
      have B : 3*y^2/R^2≤3*(f y)^2/R^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left A (by norm_num)) (sq_nonneg R)
      unfold correctedCompliance complianceLogResidual low
      rw [show -(3/R^2)*y^2=-(3*y^2/R^2) by ring]
      simp only [neg_mul,neg_div] at G
      linarith only [G,B]
    · rw [indicator_of_notMem (show y∉Iic U from h),
        indicator_of_mem (mem_Ioi.mpr (lt_of_not_ge h)),zero_add]
      unfold correctedCompliance complianceLogResidual high
      exact (original_compliance_residual_global_tail_upper (f y) R P R0).trans_eq (by ring))
  have F : (∫ y in Ioi U, f y ∂ν)≤48*V/R := by
    have C : (ν.restrict (Ioi U)).real univ=ν.real (Ioi U) := by simp [Measure.real]
    have T : U*ν.real (Ioi U) ≤ 16*V/R := calc
      _≤U*(2*V/U^2) := mul_le_mul_of_nonneg_left tailMass U0.le
      _=16*V/R := by unfold U; field_simp [R0.ne']; ring
    have M1 : (∫ y in Ioi U, y ∂ν)≤32*V/R :=
      tailMean.trans_eq (by unfold V; field_simp [R0.ne']; ring)
    have M2 : ν.real (Ioi U)*c≤16*V/R := calc
      _≤U*ν.real (Ioi U) := by
        rw [mul_comm (ν.real (Ioi U)) c]
        exact mul_le_mul_of_nonneg_right CU ENNReal.toReal_nonneg
      _≤_ := T
    unfold f
    rw [integral_add IY.integrableOn (integrable_const c),integral_const,C,smul_eq_mul]
    rw [show 48*V/R=32*V/R+16*V/R by ring]
    exact add_le_add M1 M2
  change (∫ y, correctedCompliance R (f y) ∂ν) ≤
    ∫ y, (Iic U).indicator low y + (Ioi U).indicator high y ∂ν at M
  rw [integral_add IL IH,integral_indicator measurableSet_Iic,integral_indicator measurableSet_Ioi] at M
  unfold low high at M
  rw [integral_const_mul,integral_const_mul] at M
  refine M.trans ?_
  calc
    -(3/R^2)*(∫ y in Iic U,y^2 ∂ν)+(3/R)*(∫ y in Ioi U,f y ∂ν)
      ≤ -(3/R^2)*(∫ y in Iic U,y^2 ∂ν)+(3/R)*(48*V/R) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left F (by positivity))
    _ = _ := by ring

theorem original_exposure_real_area (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    (exposureMeasure a b).real univ=a*b := by
  rw [Measure.real,exposureMeasure,←univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul,
    Measure.restrict_apply_univ,Measure.restrict_apply_univ,Real.volume_Ioc,Real.volume_Ioc,
    sub_zero,sub_zero,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]

theorem original_compliance_corrected_exposure_upper (S : SpectralPort ι)
    (x a b δ R : ℝ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (hR : 1≤R) (hBound : 8*(x+a+b)<R)
    (tailMass : (actualNu S δ hd hg).real (Ioi (R/8))≤2*variance S/(R/8)^2)
    (tailMean : (∫ y in Ioi (R/8), y ∂actualNu S δ hd hg)≤4*variance S/(R/8)) :
    (∫ y, correctedCompliance R y ∂originalComplianceGaps S x a b δ hd hg)≤
      ((-3*(∫ y in Iic (R/8),y^2 ∂actualNu S δ hd hg)+144*variance S)/R^2)*(a*b) := by
  let ν := actualNu S δ hd hg
  let E := exposureMeasure a b
  let ω := originalComplianceGaps S x a b δ hd hg
  let B := (-3*(∫ y in Iic (R/8),y^2 ∂ν)+144*variance S)/R^2
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  let _ : IsFiniteMeasure E := by unfold E exposureMeasure; infer_instance
  have I : Integrable (correctedCompliance R) ω :=
    (original_compliance_log_residual_integrable S x a b δ R hx hd hg hR).add
      (((original_compliance_gaps_first_absolute_moment S x a b δ hx hd hg).const_mul 2).div_const R)
  let F := fun p : (ℝ×ℝ)×ℝ=>correctedCompliance R (exposureGap x p)
  have J : Integrable F (E.prod ν) :=
    (integrable_map_measure (correctedCompliance_measurable R).aestronglyMeasurable
      (exposureGap_measurable x).aemeasurable).1 I
  change (∫ y, correctedCompliance R y ∂Measure.map (exposureGap x) (E.prod ν))≤B*(a*b)
  rw [integral_map (exposureGap_measurable x).aemeasurable
    (correctedCompliance_measurable R).aestronglyMeasurable,integral_prod F J]
  have P : (∫ _ : ℝ×ℝ, B ∂E)=B*(a*b) := by
    rw [integral_const,smul_eq_mul,show E.real univ=a*b from original_exposure_real_area a b ha hb,
      mul_comm]
  rw [← P]
  apply integral_mono_ae J.integral_prod_left (integrable_const B)
  filter_upwards [exposure_support_inner a b] with q hq
  have C : 0≤x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
  have T : 8*(x+q.1+q.2)<R := by linarith [hq.1.2,hq.2.2]
  exact original_conditional_compliance_corrected_upper S δ (x+q.1+q.2) R hd hg C hR T tailMass tailMean

#print axioms correctedCompliance_measurable
#print axioms original_nu_truncated_square_integrable
#print axioms original_conditional_compliance_corrected_upper
#print axioms original_exposure_real_area
#print axioms original_compliance_corrected_exposure_upper
end
end SAQG.Full.Dynamics.MovingShearUVComplianceCorrected
