import Dynamics.ComplianceCalibration
import Dynamics.ComplianceMatchedSpectrum

/-! At equal strength the rigid comparator is actually calibrated against
the physical Stieltjes guide law of the same source (§20, eqs:match).
This is a static-work identification before the dynamic shear comparison. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace SAQG.Full.Dynamics.ComplianceCone

private theorem actual_guide_probability (P : Support ℝ) (δ : ℝ)
    (hd : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    IsProbabilityMeasure (guideCDF P δ hd hg).measure :=
  ⟨guide_measure_unit P δ hd hg⟩

private theorem actual_guide_ae_nonneg (P : Support ℝ) (δ : ℝ)
    (hd : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    ∀ᵐ y ∂(guideCDF P δ hd hg).measure, 0 ≤ y := by
  have hz : 0 ≤ guideF P 0 := by rw [guideF_at_zero]; positivity
  have hy : ∀ᵐ y ∂(guideCDF P δ hd hg).measure, guideF P 0 ≤ y := by
    rw [ae_iff]
    simp only [not_le]
    change (guideCDF P δ hd hg).measure (Iio (guideF P 0)) = 0
    exact guide_measure_open_below P δ hd hg
  exact hy.mono fun _ h => hz.trans h

/-- The actual guide work uses precisely the mean of the actual rectangular
compliance. The swap is a Bochner integral swap under a proved gap bound. -/
theorem measured_static_compliance_average (P : Support ℝ) (x a b δ : ℝ)
    (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    8*Real.pi*guideWorkJ P x a b =
      ∫ y, rectangleCompliance a b (x+y) ∂(guideCDF P δ hd hg).measure := by
  let ν := (guideCDF P δ hd hg).measure
  let μ := exposureMeasure a b
  let _ : IsProbabilityMeasure ν := actual_guide_probability P δ hd hg
  let _ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  let f := fun (q : ℝ×ℝ) (y : ℝ) => (y+(x+q.1+q.2))⁻¹
  have hMeas : Measurable (Function.uncurry f) := by unfold f Function.uncurry; fun_prop
  have hB (q : (ℝ×ℝ)×ℝ) (h₁ : 0 ≤ q.1.1) (h₂ : 0 ≤ q.1.2) (h₃ : 0 ≤ q.2) :
      ‖Function.uncurry f q‖ ≤ x⁻¹ := by
    unfold Function.uncurry f
    have hp : 0 < q.2+(x+q.1.1+q.1.2) := by linarith
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_anti₀ hx (by linarith)
  have hé : ∀ᵐ q ∂μ.prod ν, ‖Function.uncurry f q‖ ≤ x⁻¹ := by
    apply (Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [exposure_support_inner a b] with q hq
      filter_upwards [actual_guide_ae_nonneg P δ hd hg] with y hy
      exact hB (q,y) hq.1.1.le hq.2.1.le hy
    · exact measurableSet_le hMeas.norm measurable_const
  have hI : Integrable (Function.uncurry f) (μ.prod ν) :=
    (integrable_const x⁻¹).mono' hMeas.aestronglyMeasurable hé
  rw [static_guide_full_stieltjes P x a b δ hx.le ha hb hd hg]
  change (∫ q, ∫ y, f q y ∂ν ∂μ) = _
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  filter_upwards with y
  unfold rectangleCompliance moment
  apply integral_congr_ae
  filter_upwards with q
  unfold f
  rw [pow_one]
  ring_nf

#print axioms measured_static_compliance_average

end SAQG.Full.Dynamics.ComplianceCone
