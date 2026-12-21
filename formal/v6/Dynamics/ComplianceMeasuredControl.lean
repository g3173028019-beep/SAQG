import Dynamics.ComplianceVisibleSpread

/-! The matching rigid gap is selected directly from the actual static
guide work and the source's actual positive Stieltjes probability.
The strict above-bottom condition follows from two visible masses. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace SAQG.Full.Dynamics.ComplianceCone

theorem real_measured_unique_rigid_control (P : Support ℝ) (x a b δ : ℝ)
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2)
    (hvis : ∃ i ∈ P.levels, ∃ j ∈ P.levels, 0 < i.weight ∧ 0 < j.weight ∧ i.mass ≠ j.mass) :
    ∃! r : ℝ, x+guideF P 0 < r ∧ rectangleCompliance a b r = 8*Real.pi*guideWorkJ P x a b := by
  let ν := (guideCDF P δ hd hg).measure
  let μ := exposureMeasure a b
  let V := fun q : ℝ×ℝ => q.1+q.2
  let F := rectangleCompliance a b
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit P δ hd hg⟩
  let _ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hμ : μ ≠ 0 := by
    apply Measure.measure_univ_pos.mp
    unfold μ exposureMeasure
    rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,
      Measure.restrict_apply_univ,Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero,
      pos_iff_ne_zero,ne_eq,mul_eq_zero]
    exact not_or.mpr ⟨(ENNReal.ofReal_pos.mpr ha).ne', (ENNReal.ofReal_pos.mpr hb).ne'⟩
  have hV : Measurable V := by unfold V; fun_prop
  have hV₀ : ∀ᵐ q ∂μ, 0 ≤ V q := by
    filter_upwards [exposure_support_inner a b] with q hq
    unfold V
    linarith [hq.1.1,hq.2.1]
  have hfloor : 0 ≤ guideF P 0 := by rw [guideF_at_zero]; positivity
  have hgap : ∀ᵐ y ∂ν, guideF P 0 ≤ y := by
    rw [ae_iff]
    simp only [not_le]
    change ν (Iio (guideF P 0)) = 0
    exact guide_measure_open_below P δ hd hg
  have hC : ContinuousOn F (Ioi 0) := by
    intro t ht
    exact (moment_hasDeriv μ V hV hV₀ t ht 0).continuousAt.continuousWithinAt
  have hInt : Integrable (fun y => F (x+y)) ν := by
    have hgmax : Continuous (fun y : ℝ => max (0:ℝ) y) :=
      (continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).max
        (continuous_id : Continuous (fun y : ℝ => y))
    have hgarg : Continuous (fun y : ℝ => x+max (0:ℝ) y) := continuous_const.add hgmax
    have Hclip : Continuous (fun y => F (x+max 0 y)) :=
      hC.comp_continuous hgarg (fun y => show 0 < x+max 0 y by linarith [le_max_left (0:ℝ) y])
    have Hclip_eq : (fun y => F (x+max 0 y)) =ᵐ[ν] fun y => F (x+y) := by
      filter_upwards [hgap] with y hy
      rw [max_eq_right (hfloor.trans hy)]
    have Hi : AEStronglyMeasurable (fun y => F (x+y)) ν :=
      Hclip.measurable.aestronglyMeasurable.congr Hclip_eq
    refine (integrable_const (x⁻¹*μ.real univ)).mono' Hi ?_
    filter_upwards [hgap] with y hy
    have hy₀ := hfloor.trans hy
    have ht : 0 < x+y := by linarith
    have Hpos : 0 < F (x+y) := moment_pos μ V hV hV₀ hμ (x+y) ht 1
    rw [Real.norm_eq_abs,abs_of_pos Hpos]
    have HInt : Integrable (fun q => ((x+y)+V q)⁻¹) μ := by
      refine (integrable_const x⁻¹).mono'
        (show Measurable (fun q => ((x+y)+V q)⁻¹) by fun_prop).aestronglyMeasurable ?_
      filter_upwards [hV₀] with q hq
      have hP : 0 < (x+y)+V q := by linarith
      rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hP.le)]
      exact inv_anti₀ hx (by linarith)
    have Hle := integral_mono_ae HInt (integrable_const x⁻¹)
      (hV₀.mono fun q hq => inv_anti₀ hx (show x ≤ x+y+V q by linarith))
    rw [integral_const,smul_eq_mul] at Hle
    simpa [F,rectangleCompliance,moment,μ,V,mul_comm] using Hle
  have hAbove : ∀ᵐ y ∂ν, x+guideF P 0 ≤ x+y :=
    hgap.mono (fun _ h => by linarith)
  have hSpread' : ν {y | x+y ≠ x+guideF P 0} ≠ 0 := by
    have he : {y | x+y ≠ x+guideF P 0} = {y | y ≠ guideF P 0} := by
      ext y
      simp
    rw [he]
    exact visible_guide_measure_not_single_atom P δ hd hg hvis
  have H := unique_rigid_gap_above_floor μ V hV hV₀ ν hμ (fun y => x+y) (x+guideF P 0)
    (by linarith) hAbove hSpread' hInt
  have hmatch : (∫ y, moment μ V (x+y) 1 ∂ν) = 8*Real.pi*guideWorkJ P x a b :=
    (measured_static_compliance_average P x a b δ hx ha.le hb.le hd hg).symm
  rw [hmatch] at H
  exact H

#print axioms real_measured_unique_rigid_control
end SAQG.Full.Dynamics.ComplianceCone
