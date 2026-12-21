import Release.MeasuredRealBoundary
import Mathlib.Tactic

/-! The exact finite loading law bounds the reciprocal uniformly in
the near-cut high strip. This is stronger than pointwise boundary convergence
and provides the dominating function for Stieltjes measure inversion. -/
namespace SAQG.Release.ReleasedHighStrip
open MeasureTheory Set SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000

private theorem poisson_nonneg (s ε y : ℝ) (he : 0 < ε) :
    0 ≤ Boundary.poisson s ε y := by unfold Boundary.poisson; positivity

theorem squaredPoisson_integrable (N : Measure ℝ) [IsFiniteMeasure N]
    (s ε : ℝ) (he : 0 < ε) :
    Integrable (fun y : ℝ => y^2*Boundary.poisson s ε y) N := by
  refine Integrable.of_bound
    ((show Measurable (fun y : ℝ => y^2*Boundary.poisson s ε y) by
      unfold Boundary.poisson; fun_prop).aestronglyMeasurable) (2*ε+2*s^2/ε) ?_
  · apply ae_of_all
    intro y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg y) (poisson_nonneg s ε y he))]
    have hD : 0 < (y-s)^2+ε^2 := by positivity
    unfold Boundary.poisson
    rw [← mul_div_assoc,div_le_iff₀ hD]
    have h := sq_nonneg (y-2*s)
    have h₁ : y^2 ≤ 2*(y-s)^2+2*s^2 := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_right h₁ he.le
    have hp : 0 ≤ 2*s^2/ε*(y-s)^2 := by positivity
    have h₃ : 2*s^2/ε * ε^2 = 2*s^2*ε := by field_simp [he.ne']
    nlinarith [mul_nonneg (show 0 ≤ 2*ε by positivity) (sq_nonneg ε)]

private theorem poisson_center_interval {s ε y : ℝ} (he : 0 < ε)
    (hy : y ∈ Ioc (s-ε) (s+ε)) : (2*ε)⁻¹ ≤ Boundary.poisson s ε y := by
  have hleft := hy.1
  have hright := hy.2
  have hq : (y-s)^2 ≤ ε^2 := by
    nlinarith [mul_nonneg (show 0 ≤ ε-(y-s) by linarith) (show 0 ≤ ε+(y-s) by linarith)]
  have hD : 0 < (y-s)^2+ε^2 := by positivity
  unfold Boundary.poisson
  rw [le_div_iff₀ hD, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (show 0 < 2*ε by positivity)]
  nlinarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complete forward response, including all separated low spectrum,
has strictly negative imaginary part in a uniform strip above threshold. -/
theorem physical_clamped_im_strip (S : SpectralPort ι) (M x a b δ s ε : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (he : 0 < ε)
    (hs : 8*MixedKernelLog.ceilingMass S (x+a+b) < s-ε) :
    -(clampedComplex (mixedExposureShearMeasure S x a b δ hx hd hg) M
      (Boundary.denominator s ε 0)).im ≥ 2*(a*b)*(M/(32*Real.pi^2)) := by
  let Q := mixedExposureShearMeasure S x a b δ hx hd hg
  let μ := actualSamples S x a b
  let U := MixedKernelLog.ceilingMass S (x+a+b)
  let g : ℝ → ℝ := highWeight U μ
  let f : ℝ → ℝ := fun y => y^2*Boundary.poisson s ε y
  let J := Ioc (s-ε) (s+ε)
  have hU : 0 < U := by
    have hs' : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold U MixedKernelLog.ceilingMass
    linarith
  have hQ := Q.finite
  have hf : Integrable f Q.mu := squaredPoisson_integrable Q.mu s ε he
  have hfpos : ∀ y, 0 ≤ f y := fun y => mul_nonneg (sq_nonneg y) (poisson_nonneg s ε y he)
  let w : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (g y/y^2)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    ((highWeight_measurable U μ).div (show Measurable (fun y : ℝ => y^2) by fun_prop))
  have hwf : ∀ᵐ y ∂volume, w y < (∞:ℝ≥0∞) := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hQ' : Q.mu.restrict (Ioi (8*U)) = volume.withDensity w := by
    unfold Q
    rw [actual_high_density_restrict S x a b δ hx ha.le hb.le hd hg]
    exact congrArg (volume.withDensity) (funext (highWeight_eq_density hU μ))
  have hInt : Integrable f (volume.withDensity w) := hQ' ▸ hf.integrableOn
  have hEq : (fun y : ℝ => (w y).toReal • f y) =
      fun y => g y*Boundary.poisson s ε y := by
    funext y
    have hp : 0 ≤ g y/y^2 := div_nonneg (highWeight_bounds hU μ y).1 (sq_nonneg y)
    change (ENNReal.ofReal (g y/y^2)).toReal •
      (y^2*Boundary.poisson s ε y) = _
    rw [ENNReal.toReal_ofReal hp,smul_eq_mul]
    by_cases h : y = 0
    · simp [h,g,highWeight,show ¬ 8*U < (0:ℝ) by linarith]
    · field_simp [h]
  have hgInt : Integrable (fun y => g y*Boundary.poisson s ε y) :=
    hEq ▸ (integrable_withDensity_iff_integrable_smul' hw hwf).1 hInt
  have hRewrite : (∫ y in Ioi (8*U), f y ∂Q.mu) = ∫ y, g y*Boundary.poisson s ε y := by
    rw [hQ',integral_withDensity_eq_integral_toReal_smul hw hwf,hEq]
  have hgpos (y : ℝ) : 0 ≤ g y := (highWeight_bounds hU μ y).1
  have hArea : μ.real univ = a*b := actualSamples_area S x a b ha.le hb.le
  have hLower (y : ℝ) (hy : y ∈ J) : a*b/ε ≤ g y*Boundary.poisson s ε y := by
    have hy' : 8*U < y := hs.trans hy.1
    have hG := highWeight_area_lower hU hy' μ
    rw [hArea] at hG
    have hP := poisson_center_interval he hy
    have heq : a*b/ε = (2*(a*b))*(2*ε)⁻¹ := by field_simp [he.ne']
    rw [heq]
    exact mul_le_mul hG hP (by positivity) (hgpos y)
  have hMass : (∫ y in J, a*b/ε) = 2*(a*b) := by
    simp only [J,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ s+ε-(s-ε))]
    field_simp [he.ne']
    ring
  have hL : 2*(a*b) ≤ ∫ y, f y ∂Q.mu := by
    rw [← hMass]
    calc
      _ ≤ ∫ y in J, g y*Boundary.poisson s ε y :=
        setIntegral_mono_on (integrableOn_const (by simp [J])) hgInt.integrableOn
          measurableSet_Ioc hLower
      _ ≤ ∫ y, g y*Boundary.poisson s ε y := setIntegral_le_integral hgInt
        (ae_of_all _ fun y => mul_nonneg (hgpos y) (poisson_nonneg s ε y he))
      _ = ∫ y in Ioi (8*U), f y ∂Q.mu := hRewrite.symm
      _ ≤ _ := setIntegral_le_integral hf (ae_of_all _ hfpos)
  change -(clampedComplex Q M (Boundary.denominator s ε 0)).im ≥ _
  have hi := clamped_lip_im_exact Q M s ε he
  have h := mul_le_mul_of_nonneg_right hL (show 0 ≤ M/(32*Real.pi^2) by positivity)
  nlinarith

theorem physical_inverse_im_strip_bound (S : SpectralPort ι) (M x a b δ s ε : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (he : 0 < ε)
    (hs : 8*MixedKernelLog.ceilingMass S (x+a+b) < s-ε) :
    let K := clampedComplex (mixedExposureShearMeasure S x a b δ hx hd hg) M
      (Boundary.denominator s ε 0)
    0 ≤ K⁻¹.im ∧ K⁻¹.im ≤ (2*(a*b)*(M/(32*Real.pi^2)))⁻¹ := by
  intro K
  let C := 2*(a*b)*(M/(32*Real.pi^2))
  have hc : 0 < C := by unfold C; positivity
  have hi : C ≤ -K.im := physical_clamped_im_strip S M x a b δ s ε hM hx ha hb hd hg he hs
  have hp : 0 < -K.im := hc.trans_le hi
  have hd' : 0 < Complex.normSq K := by
    rw [Complex.normSq_apply]; nlinarith [sq_pos_of_ne_zero (show K.im ≠ 0 by linarith)]
  rw [Complex.inv_im]
  refine ⟨div_nonneg hp.le hd'.le,?_⟩
  calc
    _ ≤ (-K.im)⁻¹ := by
      rw [div_le_iff₀ hd',mul_comm,← div_eq_mul_inv,le_div_iff₀ hp,Complex.normSq_apply]
      nlinarith [sq_nonneg K.re]
    _ ≤ _ := inv_anti₀ hc hi

#print axioms squaredPoisson_integrable
#print axioms physical_clamped_im_strip
#print axioms physical_inverse_im_strip_bound

end
end SAQG.Release.ReleasedHighStrip
