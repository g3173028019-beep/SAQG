import Dynamics.DoubleArmTiltReserve

/-! The measured second-order calibration of §22, with a uniform
fourth-order remainder on the original allowed imbalance interval.
This is a direct pair of quadratic coefficients from the same
probability law, not an assumed second-derivative relation. -/
noncomputable section
open MeasureTheory Set Filter
namespace SAQG.Full.Dynamics.DoubleArm

def actualQuietFraction (P : GuideSupport) (X a b d : ℝ) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) : ℝ :=
  ∫ y, guideRadius X y^2 ∂quietTiltLaw P X a b d hd hg

def quietFourthEnvelope (X d : ℝ) : ℝ := (1-guideRadius X d^2)⁻¹

private theorem guide_radii (X y d : ℝ) (hX : 0<X) (hd : 0<d) (hy : d≤y) :
    0<guideRadius X y ∧ guideRadius X y≤guideRadius X d ∧ guideRadius X d<1 :=
  ⟨div_pos hX (by linarith), div_le_div_of_nonneg_left hX.le (by positivity) (by linarith),
    (div_lt_one (by linarith)).2 (by linarith)⟩

theorem actual_quiet_fraction_between_zero_and_one (P : GuideSupport) (X a b d : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    0<actualQuietFraction P X a b d hd hg ∧ actualQuietFraction P X a b d hd hg<1 := by
  let μ := quietTiltLaw P X a b d hd hg
  let _ : IsProbabilityMeasure μ := actual_quiet_tilt_probability P X a b d hX ha hb hd hg
  let f := fun y : ℝ => guideRadius X y^2
  have hp : ∀ᵐ y ∂μ, 0<f y ∧ f y<1 := by
    filter_upwards [quietTiltLaw_gap P X a b d hd hg] with y hy
    have hs := guide_radii X y d hX hd hy
    refine ⟨pow_pos hs.1 2,?_⟩
    simpa only [f,one_pow] using pow_lt_pow_left₀ (hs.2.1.trans_lt hs.2.2) hs.1.le
      (by norm_num : (2:ℕ)≠0)
  have hMeas : Measurable f := by unfold f guideRadius; fun_prop
  have hI : Integrable f μ := by
    refine (integrable_const (1:ℝ)).mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [hp] with y hy
    rw [Real.norm_of_nonneg hy.1.le]
    exact hy.2.le
  have hpos {g : ℝ→ℝ} (hi : Integrable g μ) (hp : ∀ᵐ y ∂μ, 0<g y) : 0<∫ y,g y ∂μ := by
    have hs : Function.support g=ᵐ[μ] univ :=
      hp.mono (fun _ h=>by simp [Function.mem_support,h.ne'])
    exact (integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h=>h.le)) hi).2
      (by rw [measure_congr hs,measure_univ]; exact zero_lt_one)
  have hb₁ := hpos hI (hp.mono (fun _ h => h.1))
  have hb₂ := hpos ((integrable_const (1:ℝ)).sub hI)
    (hp.mono (fun _ h => sub_pos.mpr h.2))
  have h₁ : (∫ _ : ℝ, (1:ℝ) ∂μ)=1 := by simp
  change 0 < ∫ y, 1-f y ∂μ at hb₂
  rw [integral_sub (integrable_const (1:ℝ)) hI,h₁] at hb₂
  exact ⟨hb₁,sub_pos.mp hb₂⟩

private theorem scalar_calibration_remainders (ρ z D : ℝ)
    (hD : D=1-ρ^2*z^2) (hn : D≠0) :
    (D⁻¹-1-ρ^2*z^2=(ρ^4)*(D⁻¹*z^4)) ∧
    (1-(1-z^2)*D⁻¹-(1-ρ^2)*z^2=(ρ^2*(1-ρ^2))*(D⁻¹*z^4)) := by
  constructor <;> field_simp [hn] <;> rw [hD] <;> ring

theorem actual_quiet_quadratic_calibration (P : GuideSupport) (M X a b d z : ℝ)
    (hM : 0<M) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2)
    (hz : |z|≤1) :
    let β := actualQuietFraction P X a b d hd hg
    let p := measuredMovingF P M X a b z / measuredNormalF P M X a b
    let reserve := sharedLocalReserve P M X a b z / measuredNormalF P M X a b
    0≤p-1-β*z^2 ∧ p-1-β*z^2≤quietFourthEnvelope X d*z^4 ∧
      0≤reserve-(1-β)*z^2 ∧ reserve-(1-β)*z^2≤quietFourthEnvelope X d*z^4 := by
  intro β p reserve
  let μ := quietTiltLaw P X a b d hd hg
  let _ : IsProbabilityMeasure μ := actual_quiet_tilt_probability P X a b d hX ha hb hd hg
  let C := quietFourthEnvelope X d
  let r := fun y : ℝ => guideRadius X y
  let f := armMeanWeight X z
  let g := fun y => r y^2
  have hf : Integrable f μ := actual_arm_mean_weight_integrable P X a b d z hX ha hb hd hg hz
  have hgMeas : Measurable g := by unfold g r guideRadius; fun_prop
  have hgI : Integrable g μ := by
    refine (integrable_const (1:ℝ)).mono' hgMeas.aestronglyMeasurable ?_
    filter_upwards [quietTiltLaw_gap P X a b d hd hg] with y hy
    have h := guide_radii X y d hX hd hy
    have K := pow_lt_pow_left₀ (h.2.1.trans_lt h.2.2) h.1.le (by norm_num : (2:ℕ)≠0)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [one_pow] using K.le
  have hz2 : z^2 ≤ 1 := by
    have H := pow_le_pow_left₀ (abs_nonneg z) hz (2:ℕ)
    simpa only [sq_abs,one_pow] using H
  have h₁ : (∫ _ : ℝ, (1:ℝ) ∂μ)=1 := by simp
  have hP : (∫ y, f y ∂μ)=p :=
    (actual_normalized_arm_mean P M X a b d z hM hX ha hb hd hg hz).symm
  let A := fun y => f y-1-g y*z^2
  let B := fun y => 1-(1-z^2)*f y-(1-g y)*z^2
  have hA : Integrable A μ := (hf.sub (integrable_const _)).sub (hgI.mul_const _)
  have hB : Integrable B μ :=
    ((integrable_const _).sub (hf.const_mul _)).sub (((integrable_const _).sub hgI).mul_const _)
  have hβ : (∫ y, g y ∂μ)=β := rfl
  have hA' : (∫ y, A y ∂μ)=p-1-β*z^2 := by
    have hA₁ : Integrable (fun y => f y-1) μ := hf.sub (integrable_const _)
    have hA₂ : Integrable (fun y => g y*z^2) μ := hgI.mul_const _
    unfold A
    rw [integral_sub hA₁ hA₂,integral_sub hf (integrable_const (1:ℝ)),
      integral_mul_const,hP,hβ,h₁]
  have hJ := quietGuideJ_positive P X a b d hX ha hb hd hg
  have hF : 0<measuredNormalF P M X a b := by unfold measuredNormalF; positivity
  have hR : reserve=1-(1-z^2)*p := by
    unfold reserve p sharedLocalReserve
    rw [sub_div,div_self hF.ne',mul_div_assoc]
  have hB' : (∫ y, B y ∂μ)=reserve-(1-β)*z^2 := by
    have hfB : Integrable (fun y => (1-z^2)*f y) μ := hf.const_mul _
    have hB₁ : Integrable (fun y => 1-(1-z^2)*f y) μ := (integrable_const _).sub hfB
    have hB₂ : Integrable (fun y => (1-g y)*z^2) μ := ((integrable_const _).sub hgI).mul_const _
    unfold B
    rw [integral_sub hB₁ hB₂,integral_sub (integrable_const (1:ℝ)) hfB,
      integral_const_mul,integral_mul_const,integral_sub (integrable_const (1:ℝ)) hgI,hP,hβ,h₁,hR]
  have hPoint : ∀ᵐ y ∂μ, 0≤A y ∧ A y≤C*z^4 ∧ 0≤B y ∧ B y≤C*z^4 := by
    filter_upwards [quietTiltLaw_gap P X a b d hd hg] with y hy
    have h := guide_radii X y d hX hd hy
    have hD := sub_pos.mpr (guideRadius_sq_mul_lt_one X y z hX (hd.trans_le hy) hz)
    have hDr : 0<1-guideRadius X d^2 := sub_pos.mpr
      (by simpa only [one_pow] using pow_lt_pow_left₀ h.2.2 (show 0≤guideRadius X d from h.1.le.trans h.2.1) (by norm_num : (2:ℕ)≠0))
    have hInv : (1-r y^2*z^2)⁻¹ ≤ C := by
      apply inv_anti₀ hDr
      have h₀ := pow_le_pow_left₀ h.1.le h.2.1 (2:ℕ)
      have h₁ := mul_le_of_le_one_right (sq_nonneg (r y)) hz2
      change 1-guideRadius X d^2≤1-r y^2*z^2
      linarith
    have hr₂ : 0≤r y^2 ∧ r y^2≤1 := by
      refine ⟨sq_nonneg _,?_⟩
      simpa only [one_pow] using pow_le_pow_left₀ h.1.le (h.2.1.trans h.2.2.le) (2:ℕ)
    have hr₄ : (r y)^4≤1 := by
      simpa only [one_pow] using pow_le_pow_left₀ h.1.le (h.2.1.trans h.2.2.le) (4:ℕ)
    have hrP : r y^2*(1-r y^2)≤1 :=
      (mul_le_of_le_one_right hr₂.1 (by linarith [hr₂.1])).trans hr₂.2
    have ⟨eA,eB⟩ := scalar_calibration_remainders (r y) z (1-r y^2*z^2) rfl hD.ne'
    change A y=(r y)^4*((1-r y^2*z^2)⁻¹*z^4) at eA
    change B y=(r y^2*(1-r y^2))*((1-r y^2*z^2)⁻¹*z^4) at eB
    have hm : 0≤(1-r y^2*z^2)⁻¹*z^4 :=
      mul_nonneg (inv_nonneg.2 hD.le) (by positivity : 0≤z^4)
    have hBase : (1-r y^2*z^2)⁻¹*z^4≤C*z^4 :=
      mul_le_mul_of_nonneg_right hInv (by positivity : 0≤z^4)
    rw [eA,eB]
    exact ⟨mul_nonneg (pow_nonneg h.1.le 4) hm,(mul_le_of_le_one_left hm hr₄).trans hBase,
      mul_nonneg (mul_nonneg hr₂.1 (sub_nonneg.mpr hr₂.2)) hm,
      (mul_le_of_le_one_left hm hrP).trans hBase⟩
  have hInt (H : ℝ→ℝ) (hi : Integrable H μ)
      (h : ∀ᵐ y ∂μ, 0≤H y ∧ H y≤C*z^4) : 0≤(∫ y,H y ∂μ) ∧ (∫ y,H y ∂μ)≤C*z^4 := by
    refine ⟨integral_nonneg_of_ae (h.mono (fun _ h=>h.1)),?_⟩
    have hh := integral_mono_ae hi (integrable_const (C*z^4)) (h.mono (fun _ h=>h.2))
    simpa using hh
  have ansA := hInt A hA (hPoint.mono (fun _ h => ⟨h.1,h.2.1⟩))
  have ansB := hInt B hB (hPoint.mono (fun _ h => h.2.2))
  rw [hA'] at ansA
  rw [hB'] at ansB
  exact ⟨ansA.1,ansA.2,ansB.1,ansB.2⟩

#print axioms actual_quiet_fraction_between_zero_and_one
#print axioms actual_quiet_quadratic_calibration
end SAQG.Full.Dynamics.DoubleArm
