import Dynamics.DoubleArmSharedKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The original §22 normalized tilted guide law and measured coherent
reserve. The reweighting is of the same exposed physical measure,
not a newly chosen probability or a separate scalar model. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SAQG.Full.Dynamics.DoubleArm

def quietTiltDensity (P : GuideSupport) (X a b y : ℝ) : ℝ :=
  (y+X)⁻¹ / (8*Real.pi*guideWorkJ P X a b)

def quietTiltLaw (P : GuideSupport) (X a b d : ℝ) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) : Measure ℝ :=
  (doubleGuideMeasure P a b d hd hg).withDensity
    (fun y => ENNReal.ofReal (quietTiltDensity P X a b y))

def guideRadius (X y : ℝ) : ℝ := X/(y+X)

private theorem inverse_integrable_floor (μ : Measure ℝ) [IsFiniteMeasure μ] (X d : ℝ)
    (hd : 0<d) (hX : 0≤X) (hg : ∀ᵐ y ∂μ, d≤y) :
    Integrable (fun y : ℝ => (y+X)⁻¹) μ := by
  refine (integrable_const d⁻¹).mono' (by fun_prop) ?_
  filter_upwards [hg] with y hy
  have h : d ≤ y+X := by linarith
  rw [Real.norm_of_nonneg (inv_nonneg.2 (hd.le.trans h))]
  exact inv_anti₀ hd h

theorem quietGuideJ_positive (P : GuideSupport) (X a b d : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    0<guideWorkJ P X a b := by
  let μ := doubleGuideMeasure P a b d hd hg
  let _ : IsFiniteMeasure μ := doubleGuideMeasure_finite P a b d hd hg
  let f := fun y : ℝ => (y+X)⁻¹
  have hG := doubleGuideMeasure_gap P a b d hd hg
  have hp : ∀ᵐ y ∂μ, 0<f y :=
    hG.mono (fun y hy => inv_pos.2 (by linarith))
  have hI : Integrable f μ := inverse_integrable_floor μ X d hd hX.le hG
  have hs : Function.support f =ᵐ[μ] univ :=
    hp.mono (fun _ h=>by simp [Function.mem_support,h.ne'])
  have hPos := (integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h=>h.le)) hI).2
    (by rw [measure_congr hs]; exact Measure.measure_univ_pos.2 (doubleGuideMeasure_ne_zero P a b d hd hg ha hb))
  have h := measured_split_guide_transform P X a b d hd hg hX.le ha.le hb.le
  have hj : (∫ y, f y ∂μ)=8*Real.pi*guideWorkJ P X a b := by
    simpa only [μ,f,add_comm] using h.symm
  rw [hj] at hPos
  exact pos_of_mul_pos_right hPos (by positivity)

theorem actual_quiet_tilt_probability (P : GuideSupport) (X a b d : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    IsProbabilityMeasure (quietTiltLaw P X a b d hd hg) := by
  let μ := doubleGuideMeasure P a b d hd hg
  let _ : IsFiniteMeasure μ := doubleGuideMeasure_finite P a b d hd hg
  let C := 8*Real.pi*guideWorkJ P X a b
  have hC : 0<C := by
    unfold C
    have := quietGuideJ_positive P X a b d hX ha hb hd hg
    positivity
  have hG := doubleGuideMeasure_gap P a b d hd hg
  have hI : Integrable (quietTiltDensity P X a b) μ :=
    (inverse_integrable_floor μ X d hd hX.le hG).div_const C
  have hn : 0 ≤ᵐ[μ] quietTiltDensity P X a b := by
    filter_upwards [hG] with y hy
    exact div_nonneg (inv_nonneg.2 (by linarith)) hC.le
  have hJ : (∫ y : ℝ, (y+X)⁻¹ ∂μ)=C := by
    simpa only [μ,C,add_comm] using
      (measured_split_guide_transform P X a b d hd hg hX.le ha.le hb.le).symm
  constructor
  unfold quietTiltLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI hn]
  change ENNReal.ofReal (∫ y : ℝ, (y+X)⁻¹/C ∂μ)=1
  rw [integral_div,hJ,div_self hC.ne',ENNReal.ofReal_one]

theorem actual_quiet_tilt_expectation (P : GuideSupport) (X a b d : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2)
    (f : ℝ→ℝ) :
    (∫ y, f y ∂quietTiltLaw P X a b d hd hg) =
      (∫ y, (y+X)⁻¹*f y ∂doubleGuideMeasure P a b d hd hg)/(8*Real.pi*guideWorkJ P X a b) := by
  let μ := doubleGuideMeasure P a b d hd hg
  let C := 8*Real.pi*guideWorkJ P X a b
  have hG := doubleGuideMeasure_gap P a b d hd hg
  have hC : 0<C := by
    unfold C
    have := quietGuideJ_positive P X a b d hX ha hb hd hg
    positivity
  have hMeas : Measurable (fun y => ENNReal.ofReal (quietTiltDensity P X a b y)) := by
    unfold quietTiltDensity
    fun_prop
  unfold quietTiltLaw
  rw [integral_withDensity_eq_integral_toReal_smul hMeas
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f,← integral_div]
  apply integral_congr_ae
  filter_upwards [hG] with y hy
  have hdens : 0≤quietTiltDensity P X a b y :=
    div_nonneg (inv_nonneg.2 (by linarith)) hC.le
  rw [ENNReal.toReal_ofReal hdens,smul_eq_mul]
  change (y+X)⁻¹/C*f y=(y+X)⁻¹*f y/C
  ring

theorem guideRadius_sq_mul_lt_one (X y z : ℝ) (hX : 0<X) (hy : 0<y)
    (hz : |z|≤1) : guideRadius X y^2*z^2<1 := by
  have hr₀ : 0<guideRadius X y := div_pos hX (by linarith)
  have hr₁ : guideRadius X y<1 := (div_lt_one (by linarith)).2 (by linarith)
  have hs₁ : z^2≤1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg z) hz (2:ℕ)
    simpa only [sq_abs,one_pow] using hh
  have hs : guideRadius X y^2<1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ hr₁ hr₀.le (by norm_num : (2:ℕ)≠0)
  exact (mul_le_of_le_one_right (sq_nonneg _) hs₁).trans_lt hs

theorem splitScalar_tilt (X y z : ℝ) (hX : 0<X) (hy : 0<y) (hz : |z|≤1) :
    splitScalar X y z=(y+X)⁻¹*(1-guideRadius X y^2*z^2)⁻¹ := by
  have hr := sub_pos.mpr (guideRadius_sq_mul_lt_one X y z hX hy hz)
  have hC : 0<y+X := by linarith
  have h₁ := mul_le_mul_of_nonneg_left ((neg_le_abs z).trans hz) hX.le
  have h₂ := mul_le_mul_of_nonneg_left ((le_abs_self z).trans hz) hX.le
  have hp : 0<y+X+X*z := by linarith
  have hm : 0<y+X-X*z := by linarith
  have hD : 0<(y+X)^2-X^2*z^2 := by nlinarith [mul_pos hp hm]
  unfold splitScalar guideRadius
  rw [show 1-(X/(y+X))^2*z^2=((y+X)^2-X^2*z^2)/(y+X)^2 by
    field_simp [hC.ne']]
  field_simp [hC.ne',hp.ne',hm.ne',hD.ne']
  ring

theorem actual_splitScalar_integral (P : GuideSupport) (X a b d z : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2)
    (hz : |z|≤1) :
    (∫ y, splitScalar X y z ∂doubleGuideMeasure P a b d hd hg)=
      8*Real.pi*splitWork P X a b z := by
  let μ := doubleGuideMeasure P a b d hd hg
  let _ : IsFiniteMeasure μ := doubleGuideMeasure_finite P a b d hd hg
  have hG := doubleGuideMeasure_gap P a b d hd hg
  obtain ⟨hp,hm⟩ := shared_load_sides_nonnegative X z hX.le hz
  have hi₁ := inverse_integrable_floor μ (X+X*z) d hd hp hG
  have hi₂ := inverse_integrable_floor μ (X-X*z) d hd hm hG
  have hJ₁ : (∫ y : ℝ, (y+(X+X*z))⁻¹ ∂μ)=8*Real.pi*guideWorkJ P (X+X*z) a b := by
    simpa only [μ,add_comm] using
      (measured_split_guide_transform P (X+X*z) a b d hd hg hp ha.le hb.le).symm
  have hJ₂ : (∫ y : ℝ, (y+(X-X*z))⁻¹ ∂μ)=8*Real.pi*guideWorkJ P (X-X*z) a b := by
    simpa only [μ,add_comm] using
      (measured_split_guide_transform P (X-X*z) a b d hd hg hm ha.le hb.le).symm
  have he (y : ℝ) : splitScalar X y z=
      ((y+(X+X*z))⁻¹+(y+(X-X*z))⁻¹)/2 := by
    unfold splitScalar
    ring_nf
  simp_rw [he]
  change (∫ y, ((y+(X+X*z))⁻¹+(y+(X-X*z))⁻¹)/2 ∂μ)=_
  rw [integral_div,integral_add hi₁ hi₂,hJ₁,hJ₂]
  unfold splitWork
  ring

theorem actual_normalized_arm_mean (P : GuideSupport) (M X a b d z : ℝ)
    (hM : 0<M) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) (hz : |z|≤1) :
    measuredMovingF P M X a b z / measuredNormalF P M X a b =
      ∫ y, (1-guideRadius X y^2*z^2)⁻¹ ∂quietTiltLaw P X a b d hd hg := by
  have hJ := quietGuideJ_positive P X a b d hX ha hb hd hg
  rw [actual_quiet_tilt_expectation P X a b d hX ha hb hd hg]
  have he : (∫ y, (y+X)⁻¹*(1-guideRadius X y^2*z^2)⁻¹ ∂doubleGuideMeasure P a b d hd hg) =
      8*Real.pi*splitWork P X a b z := by
    rw [← actual_splitScalar_integral P X a b d z hX ha hb hd hg hz]
    apply integral_congr_ae
    filter_upwards [doubleGuideMeasure_gap P a b d hd hg] with y hy
    exact (splitScalar_tilt X y z hX (hd.trans_le hy) hz).symm
  rw [he]
  unfold measuredMovingF measuredNormalF
  field_simp [hM.ne',hJ.ne',Real.pi_ne_zero]

#print axioms actual_quiet_tilt_probability
#print axioms actual_quiet_tilt_expectation
#print axioms actual_normalized_arm_mean
end SAQG.Full.Dynamics.DoubleArm
