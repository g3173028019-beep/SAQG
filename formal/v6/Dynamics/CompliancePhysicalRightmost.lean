import Dynamics.ComplianceMeasuredControl

/-! The rightmost §20 comparison with the physical guide Stieltjes
probability, its uniquely selected rigid gap, and no artificial
integrability premises at positive base gap. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace SAQG.Full.Dynamics.ComplianceCone

private theorem rectangle_continuous_and_bound (a b x : ℝ) (hx : 0 < x) :
    ContinuousOn (rectangleCompliance a b) (Ioi 0) ∧
      ∀ t ≥ x, 0 ≤ rectangleCompliance a b t ∧
        rectangleCompliance a b t ≤ x⁻¹*(exposureMeasure a b).real univ := by
  let μ := exposureMeasure a b
  let V := fun q : ℝ×ℝ => q.1+q.2
  let _ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hV : Measurable V := by unfold V; fun_prop
  have hV₀ : ∀ᵐ q ∂μ, 0 ≤ V q := by
    filter_upwards [exposure_support_inner a b] with q hq
    unfold V
    linarith [hq.1.1,hq.2.1]
  refine ⟨?_,?_⟩
  · intro t ht
    exact (moment_hasDeriv μ V hV hV₀ t ht 0).continuousAt.continuousWithinAt
  · intro t ht
    have hp (q : ℝ×ℝ) (hq : 0 ≤ V q) : 0 < t+V q := by linarith
    have hInt : Integrable (fun q => (t+V q)⁻¹) μ := by
      refine (integrable_const x⁻¹).mono'
        (show Measurable (fun q => (t+V q)⁻¹) by fun_prop).aestronglyMeasurable ?_
      filter_upwards [hV₀] with q hq
      rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hp q hq).le)]
      exact inv_anti₀ hx (by linarith)
    have H := integral_mono_ae hInt (integrable_const x⁻¹)
      (hV₀.mono fun q hq => inv_anti₀ hx (show x ≤ t+V q by linarith))
    rw [integral_const,smul_eq_mul,mul_comm] at H
    have H₀ := integral_nonneg_of_ae (hV₀.mono fun q hq => inv_nonneg.mpr (hp q hq).le)
    simpa [rectangleCompliance,moment,μ,V] using And.intro H₀ H

private theorem actual_bottom_atom_positive (P : Support ℝ) (δ : ℝ)
    (hd : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2)
    (hvis : ∃ i ∈ P.levels, ∃ j ∈ P.levels, 0 < i.weight ∧ 0 < j.weight ∧ i.mass ≠ j.mass) :
    0 < (guideCDF P δ hd hg).measure {guideF P 0} := by
  obtain ⟨i,hi,j,hj,hwi,hwj,hn⟩ := hvis
  have hw : 0 < portWeight P i := by
    unfold portWeight
    apply mul_pos (by norm_num : 0 < (2:ℝ))
    apply total_pos _ _
    · intro t ht
      unfold pairWeight
      have h₁ := i.mass_pos
      have h₂ := t.mass_pos
      have h₃ := t.weight_nonneg
      positivity
    · refine ⟨i,hi,?_⟩
      unfold pairWeight
      have H := i.mass_pos
      positivity
  have hMom (n : ℕ) : 0 < guideMom P 0 n := by
    unfold guideMom
    apply total_pos _ _
    · intro t ht
      have h := t.mass_pos
      exact mul_nonneg (portWeight_nonneg P t) (by positivity)
    · refine ⟨i,hi,mul_pos hw ?_⟩
      have h := i.mass_pos
      positivity
  rw [guide_measure_edge_atom P δ hd hg]
  change 0 < ENNReal.ofReal ((guideMom P 0 2/(guideMom P 0 1)^2)⁻¹)
  exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (div_pos (hMom 2) (sq_pos_of_pos (hMom 1))))

theorem actual_rigid_calibrated_rightmost
    (P : Support ℝ) (M x a b δ : ℝ) (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hM : 0 < M) (hd : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2)
    (hvis : ∃ i ∈ P.levels, ∃ j ∈ P.levels, 0 < i.weight ∧ 0 < j.weight ∧ i.mass ≠ j.mass) :
    ∃! r : ℝ, x+guideF P 0 < r ∧ rectangleCompliance a b r = 8*Real.pi*guideWorkJ P x a b ∧
      ∀ z > 0, bareMovingResponse (guideCDF P δ hd hg).measure (fun y => x+y) M a b z <
        bareMatchedRigidResponse M a b r z := by
  let ν := (guideCDF P δ hd hg).measure
  let F := rectangleCompliance a b
  let B := x⁻¹*(exposureMeasure a b).real univ
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit P δ hd hg⟩
  obtain ⟨r,⟨hr,hrJ⟩,hu⟩ := real_measured_unique_rigid_control P x a b δ hx ha hb hd hg hvis
  have hfloor : 0 ≤ guideF P 0 := by rw [guideF_at_zero]; positivity
  have hgap₀ : ∀ᵐ y ∂ν, 0 ≤ y := by
    have H : ∀ᵐ y ∂ν, guideF P 0 ≤ y := by
      rw [ae_iff]
      simp only [not_le]
      change ν (Iio (guideF P 0)) = 0
      exact guide_measure_open_below P δ hd hg
    exact H.mono fun _ h => hfloor.trans h
  have hgap : ∀ᵐ y ∂ν, 0 < x+y := hgap₀.mono (fun _ h => by linarith)
  have hspread : ν {y | x+y ≠ r} ≠ 0 := by
    have hsub : {guideF P 0} ⊆ {y | x+y ≠ r} := by
      intro y hy hEq
      have hy' : y=guideF P 0 := hy
      rw [hy'] at hEq
      exact hr.ne hEq
    exact ((actual_bottom_atom_positive P δ hd hg hvis).trans_le (measure_mono hsub)).ne'
  have hF := rectangle_continuous_and_bound a b x hx
  have hB (t : ℝ) (ht : x≤t) : ‖F t‖ ≤ B := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hF.2 t ht).1]
    exact (hF.2 t ht).2
  have hclip : Continuous (fun t => F (max x t)) := by
    have hmax : Continuous (fun y : ℝ => max x y) :=
      (continuous_const : Continuous (fun _ : ℝ => x)).max
        (continuous_id : Continuous (fun y : ℝ => y))
    exact hF.1.comp_continuous hmax
      (fun y => show 0 < max x y from hx.trans_le (le_max_left x y))
  have inner (v : ℝ) (hv : 0 ≤ v) : Integrable (fun y => F (x+y+v)) ν := by
    have hc : Continuous (fun y : ℝ => F (max x (x+y+v))) :=
      hclip.comp ((continuous_const : Continuous (fun _ : ℝ => x)).add
        (continuous_id : Continuous (fun y : ℝ => y)) |>.add continuous_const)
    have he : (fun y => F (max x (x+y+v))) =ᵐ[ν] fun y => F (x+y+v) := by
      filter_upwards [hgap₀] with y hy
      rw [max_eq_right (by linarith : x≤x+y+v)]
    exact ((integrable_const B).mono' (hc.measurable.aestronglyMeasurable.congr he))
      (hgap₀.mono (fun y hy => hB _ (by linarith)))
  have hi : Integrable (fun y => F (x+y)) ν := by simpa using inner 0 le_rfl
  have hmatch : (∫ y, F (x+y) ∂ν) = F r :=
    (measured_static_compliance_average P x a b δ hx ha.le hb.le hd hg).symm.trans hrJ.symm
  refine ⟨r,⟨hr,hrJ,?_⟩,fun s hs => hu s ⟨hs.1,hs.2.1⟩⟩
  intro z hz
  let μ := feynmanExposure
  let q := shiftedPairMoment z
  have hq : Continuous q := by unfold q shiftedPairMoment; fun_prop
  have hq₀ : ∀ᵐ ξ ∂μ, 0 ≤ q ξ := by
    have H : ∀ᵐ ξ ∂μ, ξ ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [H] with ξ hξ
    exact mul_nonneg (mul_nonneg hξ.1.le (sub_nonneg.mpr hξ.2)) hz.le
  let f := fun ξ => ∫ y, F (x+y+q ξ) ∂ν
  let w := fun ξ => F (r+q ξ)
  have hW : Integrable w μ := by
    have Hc : Continuous (fun ξ => F (max x (r+q ξ))) :=
      hclip.comp (continuous_const.add hq)
    have he : (fun ξ => F (max x (r+q ξ))) =ᵐ[μ] w := by
      filter_upwards [hq₀] with ξ hξ
      unfold w
      rw [max_eq_right (by linarith)]
    exact ((integrable_const B).mono' (Hc.measurable.aestronglyMeasurable.congr he))
      (hq₀.mono (fun ξ hξ => hB _ (by linarith)))
  have hF' : Integrable f μ := by
    let J := fun p : ℝ×ℝ => F (max x (x+p.2+q p.1))
    have Hj : Continuous J := by
      apply hclip.comp
      fun_prop
    have hMeas := Hj.measurable.stronglyMeasurable.integral_prod_right' (ν := ν)
    have hEq : (fun ξ => ∫ y, J (ξ,y) ∂ν) =ᵐ[μ] f := by
      filter_upwards [hq₀] with ξ hξ
      unfold f
      apply integral_congr_ae
      filter_upwards [hgap₀] with y hy
      change F (max x (x+y+q ξ)) = F (x+y+q ξ)
      rw [max_eq_right (by linarith)]
    refine (integrable_const B).mono' (hMeas.aestronglyMeasurable.congr hEq) ?_
    filter_upwards [hq₀] with ξ hξ
    have Hp := norm_integral_le_integral_norm (μ:=ν) (fun y => F (x+y+q ξ))
    have Hin := inner (q ξ) hξ
    have Hle := integral_mono_ae Hin.norm (integrable_const B)
      (hgap₀.mono fun y hy => hB (x+y+q ξ) (by linarith))
    have hv : ν.real univ = 1 := by simp [Measure.real_def]
    rw [integral_const,hv,one_smul] at Hle
    exact Hp.trans Hle
  exact actual_prescribed_moving_kernel_lt_rigid ν (fun y => x+y) M a b r z hM ha hb
    (by linarith) hz hgap hspread hi (fun v hv => inner v hv.le) hmatch hF' hW

#print axioms actual_rigid_calibrated_rightmost
end SAQG.Full.Dynamics.ComplianceCone
