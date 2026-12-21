import Dynamics.ComplianceHigherMeasured

/-! All positive-order inverse moments on the rightmost static-matched
guide comparison (§20), at the same actual rigid calibration. -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace SAQG.Full.Dynamics.ComplianceCone

private theorem measured_rect_moment_integrable (P : Support ℝ) (x a b δ : ℝ)
    (hx : 0 < x) (hd : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) (n : ℕ) :
    Integrable (fun y => moment (exposureMeasure a b) (fun q : ℝ×ℝ => q.1+q.2)
       (x+y) (n+1)) (guideCDF P δ hd hg).measure := by
  let ν := (guideCDF P δ hd hg).measure
  let μ := exposureMeasure a b
  let C := fun q : ℝ×ℝ => q.1+q.2
  let F := fun t => moment μ C t (n+1)
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit P δ hd hg⟩
  let _ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hC : Measurable C := by unfold C; fun_prop
  have hC₀ : ∀ᵐ q ∂μ, 0 ≤ C q := by
    filter_upwards [exposure_support_inner a b] with q hq
    unfold C
    linarith [hq.1.1,hq.2.1]
  have hfloor : 0 ≤ guideF P 0 := by rw [guideF_at_zero]; positivity
  have hy₀ : ∀ᵐ y ∂ν, 0 ≤ y := by
    have H : ∀ᵐ y ∂ν, guideF P 0 ≤ y := by
      rw [ae_iff]
      simp only [not_le]
      change ν (Iio (guideF P 0))=0
      exact guide_measure_open_below P δ hd hg
    exact H.mono fun _ h => hfloor.trans h
  have hc : ContinuousOn F (Ioi 0) :=
    fun t ht => (moment_hasDeriv μ C hC hC₀ t ht n).continuousAt.continuousWithinAt
  have hmax : Continuous (fun y : ℝ => max (0:ℝ) y) :=
    (continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).max
      (continuous_id : Continuous (fun y : ℝ => y))
  have hCom : Continuous (fun y => F (x+max 0 y)) :=
    hc.comp_continuous (continuous_const.add hmax)
      (fun y => show 0 < x+max 0 y from by linarith [le_max_left (0:ℝ) y])
  have hEq : (fun y => F (x+max 0 y)) =ᵐ[ν] fun y => F (x+y) :=
    hy₀.mono (fun y h => by
      change F (x+max 0 y)=F (x+y)
      rw [max_eq_right h])
  have hMeas := hCom.measurable.aestronglyMeasurable.congr hEq
  change Integrable (fun y => F (x+y)) ν
  refine (integrable_const (((x^(n+1))⁻¹)*μ.real univ)).mono' hMeas ?_
  filter_upwards [hy₀] with y hy
  have hPos : 0 < x+y := by linarith
  have hB : ∀ᵐ q ∂μ, 0 ≤ (((x+y)+C q)^(n+1))⁻¹ ∧
      (((x+y)+C q)^(n+1))⁻¹ ≤ (x^(n+1))⁻¹ := by
    filter_upwards [hC₀] with q hq
    have hD : 0 < x+y+C q := by linarith
    refine ⟨by positivity,inv_anti₀ (by positivity) (pow_le_pow_left₀ hx.le ?_ _)⟩
    linarith
  have hI : Integrable (fun q => (((x+y)+C q)^(n+1))⁻¹) μ := by
    refine (integrable_const ((x^(n+1))⁻¹)).mono'
      (show Measurable (fun q => (((x+y)+C q)^(n+1))⁻¹) by fun_prop).aestronglyMeasurable ?_
    exact hB.mono fun q h => by
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2
  have hIpos : 0 ≤ F (x+y) := integral_nonneg_of_ae (hB.mono fun _ h => h.1)
  have H := integral_mono_ae hI (integrable_const ((x^(n+1))⁻¹)) (hB.mono fun _ h => h.2)
  rw [integral_const,smul_eq_mul,mul_comm] at H
  rwa [Real.norm_eq_abs,abs_of_nonneg hIpos]

theorem actual_measured_all_rightmost_inverse_moments
    (P : Support ℝ) (M x a b δ : ℝ) (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hM : 0 < M) (hd : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2)
    (hvis : ∃ i ∈ P.levels, ∃ j ∈ P.levels, 0 < i.weight ∧ 0 < j.weight ∧ i.mass ≠ j.mass) :
    ∃! r : ℝ, x+guideF P 0 < r ∧ rectangleCompliance a b r = 8*Real.pi*guideWorkJ P x a b ∧
      ∀ n : ℕ, rectangleHigher a b r n <
        ∫ y, rectangleHigher a b (x+y) n ∂(guideCDF P δ hd hg).measure := by
  let ν := (guideCDF P δ hd hg).measure
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit P δ hd hg⟩
  have hprob : IsProbabilityMeasure feynmanExposure := inferInstance
  obtain ⟨r,⟨hr,hrJ,hStrict⟩,hu⟩ := actual_rigid_calibrated_rightmost P M x a b δ
    hx ha hb hM hd hg hvis
  obtain ⟨r₀,hr₀,hu₀⟩ := real_measured_unique_rigid_control P x a b δ hx ha hb hd hg hvis
  refine ⟨r,⟨hr,hrJ,?_⟩,fun s hs => (hu₀ s ⟨hs.1,hs.2.1⟩).trans (hu₀ r ⟨hr,hrJ⟩).symm⟩
  intro n
  have hgap : ∀ᵐ y ∂ν, 0 < x+y := by
    have hy : ∀ᵐ y ∂ν, guideF P 0 ≤ y := by
      rw [ae_iff]
      simp only [not_le]
      change ν (Iio (guideF P 0))=0
      exact guide_measure_open_below P δ hd hg
    have hy₀ : 0 ≤ guideF P 0 := by rw [guideF_at_zero]; positivity
    exact hy.mono fun y h => by linarith
  have hspread : ν {y | x+y≠r} ≠ 0 := by
    intro h
    have he : ∀ᵐ y ∂ν, x+y=r := by simpa [ae_iff] using h
    have H (ξ : ℝ) : (∫ y, rectangleCompliance a b (x+y+shiftedPairMoment 1 ξ) ∂ν) =
        rectangleCompliance a b (r+shiftedPairMoment 1 ξ) := by
      have E := integral_congr_ae (he.mono fun y hy => by
        change rectangleCompliance a b (x+y+shiftedPairMoment 1 ξ) =
          rectangleCompliance a b (r+shiftedPairMoment 1 ξ)
        rw [hy] :
        (fun y => rectangleCompliance a b (x+y+shiftedPairMoment 1 ξ)) =ᵐ[ν]
        fun _ => rectangleCompliance a b (r+shiftedPairMoment 1 ξ))
      simpa [integral_const,Measure.real_def] using E
    have HS := hStrict 1 zero_lt_one
    unfold bareMovingResponse bareMatchedRigidResponse at HS
    change pairCM M*1*(∫ ξ, (∫ y, rectangleCompliance a b (x+y+shiftedPairMoment 1 ξ) ∂ν)
      ∂feynmanExposure) < _ at HS
    simp_rw [H] at HS
    exact lt_irrefl _ HS
  have h0 : 0 ≤ guideF P 0 := by rw [guideF_at_zero]; positivity
  exact actual_rectangle_higher_moment_strict ν (fun y => x+y) r a b ha hb (by linarith)
    n hgap hspread (measured_rect_moment_integrable P x a b δ hx hd hg 0)
    (measured_rect_moment_integrable P x a b δ hx hd hg (n+1))
    ((measured_static_compliance_average P x a b δ hx ha.le hb.le hd hg).symm.trans hrJ.symm)

#print axioms actual_measured_all_rightmost_inverse_moments
end SAQG.Full.Dynamics.ComplianceCone
