import Dynamics.DoubleArmTilt

/-! Exact normalized coherent reserve & strict all-pairs radial order
for the actual §22 measured double-arm guide. -/
noncomputable section
open MeasureTheory Set Filter
namespace SAQG.Full.Dynamics.DoubleArm

def armMeanWeight (X z y : ℝ) : ℝ := (1-guideRadius X y^2*z^2)⁻¹

def armTransmissionWeight (X z y : ℝ) : ℝ := (1-z^2)*armMeanWeight X z y

theorem quietTiltLaw_gap (P : GuideSupport) (X a b d : ℝ) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) : ∀ᵐ y ∂quietTiltLaw P X a b d hd hg, d≤y := by
  unfold quietTiltLaw
  exact (withDensity_absolutelyContinuous _ _).ae_le (doubleGuideMeasure_gap P a b d hd hg)

theorem actual_arm_mean_weight_integrable (P : GuideSupport) (X a b d z : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2)
    (hz : |z|≤1) : Integrable (armMeanWeight X z) (quietTiltLaw P X a b d hd hg) := by
  let μ := quietTiltLaw P X a b d hd hg
  let _ : IsProbabilityMeasure μ := actual_quiet_tilt_probability P X a b d hX ha hb hd hg
  have hr₀ : 0<guideRadius X d := div_pos hX (by positivity)
  have hr₁ : guideRadius X d<1 := (div_lt_one (by linarith)).2 (by linarith)
  have hC : 0<1-guideRadius X d^2 := by
    have hh := pow_lt_pow_left₀ hr₁ hr₀.le (by norm_num : (2:ℕ)≠0)
    simpa only [one_pow,sub_pos] using hh
  have hMeas : Measurable (armMeanWeight X z) := by unfold armMeanWeight guideRadius; fun_prop
  refine (integrable_const ((1-guideRadius X d^2)⁻¹)).mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [quietTiltLaw_gap P X a b d hd hg] with y hy
  have hy' := hd.trans_le hy
  have hr : 0<guideRadius X y := div_pos hX (by linarith)
  have hrle : guideRadius X y≤guideRadius X d :=
    div_le_div_of_nonneg_left hX.le (by positivity) (by linarith)
  have hz2 : z^2≤1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg z) hz (2:ℕ)
  have hC' : 1-guideRadius X d^2 ≤ 1-guideRadius X y^2*z^2 := by
    have H := pow_le_pow_left₀ hr.le hrle (2:ℕ)
    have H' := mul_le_of_le_one_right (sq_nonneg (guideRadius X y)) hz2
    linarith
  unfold armMeanWeight
  rw [Real.norm_of_nonneg (inv_nonneg.2 (hC.le.trans hC'))]
  exact inv_anti₀ hC hC'

theorem actual_normalized_coherent_reserve (P : GuideSupport) (M X a b d z : ℝ)
    (hM : 0<M) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) (hz : |z|≤1) :
    sharedLocalReserve P M X a b z / measuredNormalF P M X a b =
      z^2*(∫ y, (1-guideRadius X y^2)/(1-guideRadius X y^2*z^2) ∂quietTiltLaw P X a b d hd hg) := by
  let μ := quietTiltLaw P X a b d hd hg
  let _ : IsProbabilityMeasure μ := actual_quiet_tilt_probability P X a b d hX ha hb hd hg
  have hJ := quietGuideJ_positive P X a b d hX ha hb hd hg
  have hF : 0<measuredNormalF P M X a b := by unfold measuredNormalF; positivity
  unfold sharedLocalReserve
  rw [sub_div,div_self hF.ne',mul_div_assoc,actual_normalized_arm_mean P M X a b d z hM hX ha hb hd hg hz]
  change 1-(1-z^2)*(∫ y,armMeanWeight X z y ∂μ)=z^2*(∫ y, _ ∂μ)
  have hI := actual_arm_mean_weight_integrable P X a b d z hX ha hb hd hg hz
  have h₁ : (∫ _ : ℝ, (1:ℝ) ∂μ)=1 := by simp
  calc
    _ = (∫ _ : ℝ, (1:ℝ) ∂μ)-(∫ y : ℝ, (1-z^2)*armMeanWeight X z y ∂μ) := by
      rw [h₁,integral_const_mul]
    _ = (∫ y : ℝ, 1-(1-z^2)*armMeanWeight X z y ∂μ) :=
      (integral_sub (integrable_const (1:ℝ)) (hI.const_mul _)).symm
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [quietTiltLaw_gap P X a b d hd hg] with y hy
      let D := 1-guideRadius X y^2*z^2
      have hD : D≠0 := (sub_pos.mpr (guideRadius_sq_mul_lt_one X y z hX (hd.trans_le hy) hz)).ne'
      change 1-(1-z^2)*D⁻¹ = z^2*((1-guideRadius X y^2)/D)
      rw [show 1-(1-z^2)*D⁻¹ = (D-(1-z^2))*D⁻¹ by
          conv_rhs => rw [sub_mul,mul_inv_cancel₀ hD],
        show D-(1-z^2)=z^2*(1-guideRadius X y^2) by unfold D; ring,
        div_eq_mul_inv,mul_assoc]

private theorem strict_expectation_of_ae_strict {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f g : ℝ→ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, f x<g x) : (∫ x, f x ∂μ)<∫ x, g x ∂μ := by
  have hp : ∀ᵐ x ∂μ, 0<(g-f) x := h.mono (fun _ h => sub_pos.mpr h)
  have hs : Function.support (g-f)=ᵐ[μ] univ :=
    hp.mono (fun x h => by
      simp only [Function.mem_support,Set.mem_univ,iff_true]
      exact h.ne')
  have hPos := (integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h=>h.le)) (hg.sub hf)).2
    (by rw [measure_congr hs,measure_univ]; exact zero_lt_one)
  change 0 < ∫ x, g x-f x ∂μ at hPos
  rw [integral_sub hg hf] at hPos
  exact sub_pos.mp hPos

theorem actual_strict_radial_tension_and_transmission (P : GuideSupport) (M X a b d z w : ℝ)
    (hM : 0<M) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) (hz : |z|≤1) (hw : |w|≤1) (hzw : |z| < |w|) :
    measuredMovingF P M X a b z < measuredMovingF P M X a b w ∧
      (1-w^2)*measuredMovingF P M X a b w < (1-z^2)*measuredMovingF P M X a b z := by
  let μ := quietTiltLaw P X a b d hd hg
  let _ : IsProbabilityMeasure μ := actual_quiet_tilt_probability P X a b d hX ha hb hd hg
  have hi := actual_arm_mean_weight_integrable P X a b d z hX ha hb hd hg hz
  have hj := actual_arm_mean_weight_integrable P X a b d w hX ha hb hd hg hw
  have hSquares : z^2<w^2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ hzw (abs_nonneg z) (by norm_num : (2:ℕ)≠0)
  have hPoint : ∀ᵐ y ∂μ, armMeanWeight X z y<armMeanWeight X w y ∧
    armTransmissionWeight X w y<armTransmissionWeight X z y := by
    filter_upwards [quietTiltLaw_gap P X a b d hd hg] with y hy
    have hy' := hd.trans_le hy
    have hρ₀ : 0<guideRadius X y := div_pos hX (by linarith)
    have hρ₁ : guideRadius X y<1 := (div_lt_one (by linarith)).2 (by linarith)
    have hρ₂ : guideRadius X y^2<1 := by
      simpa only [one_pow] using pow_lt_pow_left₀ hρ₁ hρ₀.le (by norm_num : (2:ℕ)≠0)
    have hDz := sub_pos.mpr (guideRadius_sq_mul_lt_one X y z hX hy' hz)
    have hDw := sub_pos.mpr (guideRadius_sq_mul_lt_one X y w hX hy' hw)
    constructor
    · unfold armMeanWeight
      apply (inv_lt_inv₀ hDz hDw).2
      linarith [mul_lt_mul_of_pos_left hSquares (pow_pos hρ₀ 2)]
    · unfold armTransmissionWeight armMeanWeight
      rw [← div_eq_mul_inv,← div_eq_mul_inv,div_lt_div_iff₀ hDw hDz]
      apply sub_pos.mp
      rw [show (1-z^2)*(1-guideRadius X y^2*w^2)-(1-w^2)*(1-guideRadius X y^2*z^2)=
          (w^2-z^2)*(1-guideRadius X y^2) by ring]
      exact mul_pos (sub_pos.mpr hSquares) (sub_pos.mpr hρ₂)
  have hWork := strict_expectation_of_ae_strict hi hj (hPoint.mono (fun _ hh => hh.1))
  have hTrans := strict_expectation_of_ae_strict (hj.const_mul (1-w^2)) (hi.const_mul (1-z^2))
    (hPoint.mono (fun _ hh => hh.2))
  change (∫ y, (1-w^2)*armMeanWeight X w y ∂μ)<∫ y,(1-z^2)*armMeanWeight X z y ∂μ at hTrans
  rw [integral_const_mul,integral_const_mul] at hTrans
  have hJ := quietGuideJ_positive P X a b d hX ha hb hd hg
  have hF : 0<measuredNormalF P M X a b := by unfold measuredNormalF; positivity
  have hzM : (∫ y,armMeanWeight X z y ∂μ)=measuredMovingF P M X a b z / measuredNormalF P M X a b :=
    (actual_normalized_arm_mean P M X a b d z hM hX ha hb hd hg hz).symm
  have hwM : (∫ y,armMeanWeight X w y ∂μ)=measuredMovingF P M X a b w / measuredNormalF P M X a b :=
    (actual_normalized_arm_mean P M X a b d w hM hX ha hb hd hg hw).symm
  rw [hzM,hwM] at hWork hTrans
  rw [← mul_div_assoc,← mul_div_assoc] at hTrans
  exact ⟨(div_lt_div_iff_of_pos_right hF).mp hWork,(div_lt_div_iff_of_pos_right hF).mp hTrans⟩

#print axioms actual_normalized_coherent_reserve
#print axioms actual_strict_radial_tension_and_transmission
end SAQG.Full.Dynamics.DoubleArm
