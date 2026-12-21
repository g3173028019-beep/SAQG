import Dynamics.GuideSectionSix

namespace SAQG.Full.Dynamics
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 600000

/-- A guide having positive spectral weight above the static gap responds strictly
less than the rigid guide with the same gap, at every admissible intercept. -/
theorem measuredGuide_strict_suppression (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j ∈ P.levels, δ≤j.mass^2) (c : ℝ) (hc : -guideF P 0<c)
    (htail : 0 < (guideCDF P δ hδ hg).measure (Ioi (guideF P 0))) :
    measuredAbsoluteGuide P δ hδ hg c < (guideF P 0+c)⁻¹ := by
  let μ := (guideCDF P δ hδ hg).measure
  let e := guideF P 0
  let f := fun y : ℝ => (c+y)⁻¹
  let g := fun _ : ℝ => (e+c)⁻¹
  have hu : μ univ=1 := guide_measure_unit P δ hδ hg
  letI : IsProbabilityMeasure μ := ⟨hu⟩
  have hY : ∀ᵐ y ∂μ, e≤y := by
    rw [ae_iff]
    have hs : {y : ℝ | ¬ e≤y} = Iio e := by ext y; simp [not_le]
    rw [hs]
    exact guide_measure_open_below P δ hδ hg
  have hp : 0<e+c := by change -e<c at hc; linarith
  have hfg : f ≤ᵐ[μ] g := hY.mono fun y hy =>
    inv_anti₀ hp (show e+c≤c+y by linarith)
  have hi : Integrable f μ := by
    refine (integrable_const ((e+c)⁻¹:ℝ)).mono' (by unfold f; fun_prop) ?_
    filter_upwards [hY,hfg] with y hy h
    have hcy : 0<c+y := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (show 0<f y from inv_pos.mpr hcy)]
    exact h
  have hgint : Integrable g μ := integrable_const _
  have hcmp := integral_mono_ae hi hgint hfg
  have hlt : (∫ y, f y ∂μ) < ∫ y, g y ∂μ := by
    apply lt_of_le_of_ne hcmp
    intro heq
    have hfe := (integral_eq_iff_of_ae_le hi hgint hfg).mp heq
    change ∀ᵐ y ∂μ, f y = g y at hfe
    rw [ae_iff] at hfe
    have hsub : Ioi e ⊆ {y : ℝ | ¬ f y = g y} := by
      intro y hy
      have hy' : e<y := mem_Ioi.mp hy
      exact (show f y < g y from inv_strictAnti₀ hp (by linarith)).ne
    have hh : μ (Ioi e)=0 := le_antisymm ((measure_mono hsub).trans hfe.le) bot_le
    exact (ne_of_gt htail) hh
  have hreal : μ.real univ = 1 := by simp [Measure.real, hu]
  simpa only [measuredAbsoluteGuide,inverseGuideMoment,pow_one,f,g,integral_const,
    hreal,one_smul] using hlt

#print axioms measuredGuide_strict_suppression

end
end SAQG.Full.Dynamics
