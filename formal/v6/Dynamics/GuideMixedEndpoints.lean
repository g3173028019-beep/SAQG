import Dynamics.GuideAbsoluteTest

/-! §6 (1382–1386), the absolute two-station endpoint test, on the
original measured static guide. The clamp only provides a continuous
extension for FTC; at positive stations it is identically inactive. -/
noncomputable section
open Set Filter MeasureTheory Topology
namespace SAQG.Full.Dynamics

private theorem endpointFTCRight {f : ℝ→ℝ} (hf : Continuous f) (b : ℝ) :
    HasDerivAt (fun c => ∫ t in (0:ℝ)..c,f t) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem continuous_station_moving_window {G : ℝ→ℝ} (hG : Continuous G) (x a : ℝ) :
    Continuous (fun v : ℝ => ∫ u in (0:ℝ)..a,G (x+u+v)) := by
  let F := fun c => ∫ t in (0:ℝ)..c,G t
  have hF : Continuous F := (intervalIntegral.differentiable_integral_of_continuous hG).continuous
  have H (v : ℝ) : (∫ u in (0:ℝ)..a,G (x+u+v))=F (a+(x+v))-F (x+v) := by
    simp_rw [show ∀ u : ℝ, x+u+v=u+(x+v) from fun u => by ring]
    rw [intervalIntegral.integral_comp_add_right,zero_add]
    have H := intervalIntegral.integral_add_adjacent_intervals
      (hG.intervalIntegrable (μ:=volume) 0 (x+v)) (hG.intervalIntegrable (μ:=volume) (x+v) (a+(x+v)))
    unfold F
    linarith
  simp_rw [H]
  exact (hF.comp (by fun_prop)).sub (hF.comp (by fun_prop))

private theorem station_product_eq_iterated {G : ℝ→ℝ} (hG : Continuous G) (x a b : ℝ)
    (ha : 0≤a) (hb : 0≤b) :
    (∫ q, G (x+q.1+q.2) ∂exposureMeasure a b)=
      ∫ v in (0:ℝ)..b, (∫ u in (0:ℝ)..a,G (x+u+v)) := by
  let F := fun q : ℝ×ℝ => G (x+q.1+q.2)
  have hF : Continuous F := hG.comp (by fun_prop)
  have hK : IsCompact (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) :=
    isCompact_Icc.prod isCompact_Icc
  have hI : Integrable F (exposureMeasure a b) := by
    unfold exposureMeasure
    rw [Measure.prod_restrict]
    have h := hF.continuousOn.integrableOn_compact (μ:=(volume : Measure ℝ).prod (volume : Measure ℝ)) hK
    exact h.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold exposureMeasure at hI ⊢
  rw [intervalIntegral.integral_of_le hb]
  simp_rw [intervalIntegral.integral_of_le ha]
  exact integral_prod_symm F hI

private def stationGuideRaw (P : Support ℝ) (d : ℝ) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) (c : ℝ) : ℝ :=
  inverseGuideMoment (guideCDF P d hd hg).measure 1 c

private theorem stationGuide_on_nonnegative (P : Support ℝ) (d : ℝ) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) :
    ContinuousOn (stationGuideRaw P d hd hg) (Ici (0:ℝ)) := by
  let μ := (guideCDF P d hd hg).measure
  let _ : IsProbabilityMeasure μ := ⟨guide_measure_unit P d hd hg⟩
  let e := guideF P 0
  have he : 0<e := by
    have h := (compressedPort_bound P 0 0 d (by norm_num) (by norm_num) hd hg).1
    unfold e
    rw [guideF_matches P 0 (by norm_num)]
    exact inv_pos.mpr (by simpa only [compressedPort,zero_mul,add_zero,div_one] using h)
  have hy : ∀ᵐ y ∂μ, e≤y := by
    rw [ae_iff]
    simp only [not_le]
    change (guideCDF P d hd hg).measure (Iio (guideF P 0))=0
    exact guide_measure_open_below P d hd hg
  intro c hc
  have hc' : 0≤c := hc
  exact (inverseGuideMoment_derivative μ 1 e c hy (by linarith)).continuousAt.continuousWithinAt

private def stationGuideExtension (P : Support ℝ) (d : ℝ) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) (c : ℝ) : ℝ :=
  stationGuideRaw P d hd hg (max c 0)

private theorem stationGuideExtension_continuous (P : Support ℝ) (d : ℝ) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) :
    Continuous (stationGuideExtension P d hd hg) :=
  (stationGuide_on_nonnegative P d hd hg).comp_continuous
    (continuous_id.max continuous_const) (fun t => le_max_right t 0)

private theorem actual_guide_two_station_window (P : Support ℝ) (x a b d : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) :
    8*Real.pi*guideWorkJ P x a b =
      ∫ v in (0:ℝ)..b, (∫ u in (0:ℝ)..a,stationGuideExtension P d hd hg (x+u+v)) := by
  rw [static_guide_full_stieltjes P x a b d hx ha hb hd hg,
    ← station_product_eq_iterated (stationGuideExtension_continuous P d hd hg) x a b ha hb]
  apply integral_congr_ae
  filter_upwards [exposure_support_inner a b] with q hq
  have hq' : 0≤x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
  unfold stationGuideExtension stationGuideRaw inverseGuideMoment
  rw [max_eq_left hq']
  simp_rw [pow_one,add_comm (x+q.1+q.2)]

private theorem actual_guide_derivative_in_second_station (P : Support ℝ) (x a b d : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) :
    HasDerivAt (fun t => guideWorkJ P x a t)
      ((∫ u in (0:ℝ)..a,stationGuideExtension P d hd hg (x+u+b))/(8*Real.pi)) b := by
  let H := fun v : ℝ => ∫ u in (0:ℝ)..a,stationGuideExtension P d hd hg (x+u+v)
  have hH : Continuous H := continuous_station_moving_window (stationGuideExtension_continuous P d hd hg) x a
  have ht := (endpointFTCRight hH b).div_const (8*Real.pi)
  apply ht.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hb] with t ht
  have h := actual_guide_two_station_window P x a t d hx ha (show 0<t from ht).le hd hg
  apply (eq_div_iff (by positivity : 8*Real.pi≠0)).2
  simpa only [mul_comm,H] using h

theorem actual_guide_mixed_station_hasDeriv (P : Support ℝ) (x a b d : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) :
    HasDerivAt (fun u => deriv (fun v => guideWorkJ P x u v) b)
      ((∫ y, (y+(x+a+b))⁻¹ ∂(guideCDF P d hd hg).measure)/(8*Real.pi)) a := by
  let f := fun u => stationGuideExtension P d hd hg (x+u+b)
  have hf : Continuous f := (stationGuideExtension_continuous P d hd hg).comp (by fun_prop)
  have H := (endpointFTCRight hf a).div_const (8*Real.pi)
  have hE : f a=(∫ y, (y+(x+a+b))⁻¹ ∂(guideCDF P d hd hg).measure) := by
    unfold f stationGuideExtension stationGuideRaw inverseGuideMoment
    rw [max_eq_left (by positivity : 0≤x+a+b)]
    simp_rw [pow_one,add_comm (x+a+b)]
  rw [hE] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with t ht
  exact (actual_guide_derivative_in_second_station P x t b d hx (show 0<t from ht).le hb hd hg).deriv

theorem actual_guide_mixed_station_exact (P : Support ℝ) (x a b d : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) :
    8*Real.pi*deriv (fun u => deriv (fun v => guideWorkJ P x u v) b) a =
      ∫ y, (y+(x+a+b))⁻¹ ∂(guideCDF P d hd hg).measure := by
  rw [(actual_guide_mixed_station_hasDeriv P x a b d hx ha hb hd hg).deriv]
  field_simp [Real.pi_ne_zero]

#print axioms actual_guide_mixed_station_hasDeriv
#print axioms actual_guide_mixed_station_exact
end SAQG.Full.Dynamics
