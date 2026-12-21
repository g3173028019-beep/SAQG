import Dynamics.MovingShearUVPairCorrected
import Dynamics.MovingShearNuLogMean

/-! §30: the independently exposed, actual sorted pair sampler and the
same loaded compliance gaps have exactly paired first and log means.
Real expectations use the original Markov kernel and pushforward,
without replacing the rectangle by a sampled or normalized surrogate. -/
namespace SAQG.Full.Dynamics.MovingShearUVExposureMeans

open SAQG.Quantum SAQG.Release.MeasuredTimelike
open MovingShearUVActualPair MovingShearUVAnchor MovingShearNuBase MovingShearNuFirstMean
open MovingShearNuLogMean MovingShearUVMeasuredDifference MovingShearUVResidualAverage
open MovingShearUVPairCorrected MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory

noncomputable section
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem real_loadedLevel_probe (S : SpectralPort ι) (B : ℝ) (c : LoadRange B)
    (f : ℝ→ℝ) :
    (∫ y, f y ∂loadedLevelLaw S B c)=
      ∑ i, (loadedPort S c.val c.property.1).p i*f ((loadedPort S c.val c.property.1).mass i) := by
  unfold loadedLevelLaw
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure,integral_dirac,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ENNReal.toReal_ofReal ((loadedPort S c.val c.property.1).p_nonneg i)]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private theorem real_pair_sampling_probe (S : SpectralPort ι) (B : ℝ) (c : LoadRange B)
    (f : ℝ×ℝ→ℝ)
    (hI : Integrable (fun q : ResolvedPair => f q.1) (pairSamplingKernel S B c)) :
    (∫ q : ResolvedPair, f q.1 ∂pairSamplingKernel S B c) =
      ∑ ij : ι×ι, loadedPairWeight S c.val c.property.1 ij.1 ij.2 *
        f ((loadedPort S c.val c.property.1).mass ij.1,(loadedPort S c.val c.property.1).mass ij.2) := by
  let ν := loadedLevelLaw S B c
  let _ : IsProbabilityMeasure ν := loadedLevelLaw_probability S B c
  let _ : IsProbabilityMeasure parameterMeasure := parameter_probability
  have hK : pairSamplingKernel S B c=(ν.prod ν).prod parameterMeasure := by
    unfold pairSamplingKernel
    rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply]
    rfl
  rw [hK] at hI ⊢
  have hf : Integrable f (ν.prod ν) :=
    (Integrable.comp_fst_iff (IsProbabilityMeasure.ne_zero parameterMeasure)).1 hI
  rw [integral_prod _ hI]
  have hUniv : parameterMeasure.real univ=1 := by simp [Measure.real]
  simp only [integral_const, hUniv, one_smul]
  rw [integral_prod _ hf,Fintype.sum_prod_type]
  have fiber (m : ℝ) : (∫ y, f (m,y) ∂ν)=
      ∑ j, (loadedPort S c.val c.property.1).p j*f (m,(loadedPort S c.val c.property.1).mass j) :=
    real_loadedLevel_probe S B c (fun y=>f (m,y))
  simp_rw [fiber]
  unfold ν
  rw [real_loadedLevel_probe S B c]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold loadedPairWeight
  ring

theorem original_pair_sampler_real_exposure_probe (S : SpectralPort ι) (x a b : ℝ)
    (f : ℝ×ℝ→ℝ) (hMeas : Measurable f)
    (hI : Integrable (fun q : ResolvedPair=>f q.1) (actualSamples S x a b)) :
    let t := actualBoundedLoad x a b
    (∫ q : ResolvedPair, f q.1 ∂actualSamples S x a b)=
      ∫ r, ∑ ij : ι×ι, loadedPairWeight S (t r).val (t r).property.1 ij.1 ij.2 *
        f ((loadedPort S (t r).val (t r).property.1).mass ij.1,
          (loadedPort S (t r).val (t r).property.1).mass ij.2) ∂exposureMeasure a b := by
  intro t
  let B := max 0 (x+a+b)
  let E := exposureMeasure a b
  let _ : IsFiniteMeasure E := by unfold E exposureMeasure; infer_instance
  have hT : Measurable t := clippedLoad_measurable x B (le_max_left _ _)
  let κ := (pairSamplingKernel S B).comap t hT
  let F := fun q : ResolvedPair=>f q.1
  have MF : Measurable F := hMeas.comp measurable_fst
  change Integrable F (κ ∘ₘ E) at hI
  have hA := Measure.ae_integrable_of_integrable_comp hI
  have hComp := hI
  rw [← Measure.snd_compProd] at hComp
  have hP : Integrable (fun z : (ℝ×ℝ)×ResolvedPair => F z.2) (E ⊗ₘ κ) :=
    (integrable_map_measure MF.aestronglyMeasurable measurable_snd.aemeasurable).1 hComp
  change (∫ q, F q ∂(κ ∘ₘ E)) = _
  rw [← Measure.snd_compProd]
  change (∫ q, F q ∂Measure.map Prod.snd (E ⊗ₘ κ))=_
  rw [integral_map measurable_snd.aemeasurable MF.aestronglyMeasurable, Measure.integral_compProd hP]
  apply integral_congr_ae
  filter_upwards [hA] with r hr
  have hκ : κ r=pairSamplingKernel S B (t r) := Kernel.comap_apply _ hT r
  rw [hκ] at hr
  change (∫ q, F q ∂κ r)=_
  rw [hκ]
  exact real_pair_sampling_probe S B (t r) f hr

omit [DecidableEq ι] in
theorem original_compliance_gap_exposure_probe (S : SpectralPort ι) (x a b δ : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (f : ℝ→ℝ) (hM : Measurable f)
    (hI : Integrable f (originalComplianceGaps S x a b δ hd hg)) :
    (∫ y, f y ∂originalComplianceGaps S x a b δ hd hg) =
      ∫ r : ℝ×ℝ, ∫ y, f (y+(x+r.1+r.2)) ∂actualNu S δ hd hg ∂exposureMeasure a b := by
  let ν := actualNu S δ hd hg
  let E := exposureMeasure a b
  let _ : IsFiniteMeasure E := by unfold E exposureMeasure; infer_instance
  let _ : IsProbabilityMeasure ν :=
    ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  have H : Integrable (fun q=>f (exposureGap x q)) (E.prod ν) :=
    (integrable_map_measure hM.aestronglyMeasurable (exposureGap_measurable x).aemeasurable).1 hI
  change (∫ y, f y ∂Measure.map (exposureGap x) (E.prod ν))=_
  rw [integral_map (exposureGap_measurable x).aemeasurable hM.aestronglyMeasurable,integral_prod _ H]
  rfl

private theorem log_abs_by_positive_floor (δ y : ℝ) (hd : 0<δ) (hy : δ≤y) :
    |Real.log y|≤|Real.log δ|+y := by
  have hy0 := hd.trans_le hy
  have hL := Real.log_le_log hd hy
  have hU := Real.log_le_sub_one_of_pos hy0
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [hL,neg_abs_le (Real.log δ),hy0]
  · linarith only [hU,abs_nonneg (Real.log δ)]

theorem original_pair_log_sample_integrable (S : SpectralPort ι) (x a b δ : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    Integrable (fun q : ResolvedPair=>Real.log (Real.sqrt q.1.1*Real.sqrt q.1.2))
      (actualSamples S x a b) := by
  let f := fun q : ResolvedPair=>Real.log (Real.sqrt q.1.1*Real.sqrt q.1.2)
  have Mf : Measurable f := by unfold f; fun_prop
  have h := (integrable_const |Real.log δ|).add
    ((original_pair_mass_sum_integrable S x a b δ hd hg).div_const 2)
  refine h.mono' Mf.aestronglyMeasurable ?_
  filter_upwards [original_pair_sampler_mass_square_box S x a b δ hg] with q hq
  have hp := hd.trans_le hq.1.1
  have hn := hd.trans_le hq.2.1
  rw [Real.norm_eq_abs]
  rw [Real.log_mul (Real.sqrt_pos.mpr hp).ne' (Real.sqrt_pos.mpr hn).ne',
      Real.log_sqrt hp.le,Real.log_sqrt hn.le,← add_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have A := log_abs_by_positive_floor δ q.1.1 hd hq.1.1
  have B := log_abs_by_positive_floor δ q.1.2 hd hq.2.1
  have T := abs_add_le (Real.log q.1.1) (Real.log q.1.2)
  change |Real.log q.1.1 + Real.log q.1.2|/2 ≤ |Real.log δ|+(q.1.1+q.1.2)/2
  linarith only [A,B,T]

omit [DecidableEq ι] in
theorem original_compliance_log_sample_integrable (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    Integrable Real.log (originalComplianceGaps S x a b δ hd hg) := by
  let _ := originalComplianceGaps_finite S x a b δ hd hg
  have H := (integrable_const |Real.log δ|).add
    (original_compliance_gaps_first_absolute_moment S x a b δ hx hd hg)
  refine H.mono' Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [original_compliance_gaps_delta S x a b δ hx hd hg] with y hy
  rw [Real.norm_eq_abs]
  exact log_abs_by_positive_floor δ y hd hy

theorem original_exposure_pair_and_compliance_first_mean (S : SpectralPort ι)
    (x a b δ : ℝ) (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    (∫ q : ResolvedPair, q.1.1+q.1.2 ∂actualSamples S x a b)=
      2*(∫ y : ℝ, y ∂originalComplianceGaps S x a b δ hd hg) := by
  let f := fun z : ℝ×ℝ=>z.1+z.2
  change (∫ q : ResolvedPair, f q.1 ∂actualSamples S x a b)=_
  rw [original_pair_sampler_real_exposure_probe S x a b f (by unfold f; fun_prop)
    (original_pair_mass_sum_integrable S x a b δ hd hg),
    original_compliance_gap_exposure_probe S x a b δ hd hg (fun y : ℝ=>y) measurable_id
    (original_compliance_gaps_first_absolute_moment S x a b δ hx hd hg),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [exposure_support_inner a b] with r hr
  let t := actualBoundedLoad x a b r
  have hT : t.val=x+r.1+r.2 :=
    original_pair_sampler_actual_load_on_rectangle x a b r hx hr.1 hr.2
  have H := original_pair_sampler_first_moment_at_load S t.val t.property.1
  have J := original_pair_and_compliance_share_first_mean S δ t.val hd hg t.property.1
  rw [original_first_loaded_mass_moment S t.val t.property.1] at J
  rw [← J] at H
  exact H.trans (congrArg (fun c : ℝ=>2*(∫ y, y+c ∂actualNu S δ hd hg)) hT)

theorem original_exposure_pair_and_compliance_log_mean (S : SpectralPort ι)
    (x a b δ : ℝ) (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    (∫ q : ResolvedPair, Real.log (Real.sqrt q.1.1*Real.sqrt q.1.2) ∂actualSamples S x a b)=
      ∫ y, Real.log y ∂originalComplianceGaps S x a b δ hd hg := by
  let f := fun z : ℝ×ℝ=>Real.log (Real.sqrt z.1*Real.sqrt z.2)
  change (∫ q : ResolvedPair, f q.1 ∂actualSamples S x a b)=_
  rw [original_pair_sampler_real_exposure_probe S x a b f (by unfold f; fun_prop)
    (original_pair_log_sample_integrable S x a b δ hd hg),
    original_compliance_gap_exposure_probe S x a b δ hd hg Real.log Real.measurable_log
      (original_compliance_log_sample_integrable S x a b δ hx hd hg)]
  apply integral_congr_ae
  filter_upwards [exposure_support_inner a b] with r hr
  let t := actualBoundedLoad x a b r
  have hT : t.val=x+r.1+r.2 :=
    original_pair_sampler_actual_load_on_rectangle x a b r hx hr.1 hr.2
  have H := original_pair_sampler_log_moment_at_load S t.val t.property.1
  have J := (original_pair_and_compliance_share_log_mean S δ t.val hd hg t.property.1).2
  rw [← J] at H
  exact H.trans (congrArg (fun c : ℝ=>∫ y, Real.log (y+c) ∂actualNu S δ hd hg) hT)

#print axioms original_pair_sampler_real_exposure_probe
#print axioms original_compliance_gap_exposure_probe
#print axioms original_pair_log_sample_integrable
#print axioms original_compliance_log_sample_integrable
#print axioms original_exposure_pair_and_compliance_first_mean
#print axioms original_exposure_pair_and_compliance_log_mean
end
end SAQG.Full.Dynamics.MovingShearUVExposureMeans
