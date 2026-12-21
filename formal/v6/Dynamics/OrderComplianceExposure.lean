import Dynamics.OrderComplianceCalibration

/-! Relate the literal compliance kernel on the original load
rectangle to the matched-rigid comparison's compliance average,
without changing the source's Feynman fraction or fitting F again. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SAQG.Full.Dynamics
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

def physicalRectangleCompliance (a b s : ℝ) : ℝ :=
  ∫ q : ℝ×ℝ, (s+q.1+q.2)⁻¹ ∂exposureMeasure a b

theorem literalComplianceExposure_cdf_average (P : Support ℝ) (δ x a b z : ℝ)
    (hd : 0 < δ) (hg : ∀ i ∈ P.levels, δ ≤ i.mass^2)
    (hx : 0 < x) (hz : 0 ≤ z) :
    (∫ q, literalComplianceRadial P (x+q.1+q.2) z ∂exposureMeasure a b) =
      ∫ u, ∫ y, physicalRectangleCompliance a b (x+y+parameterFraction u*z)
        ∂(guideCDF P δ hd hg).measure ∂parameterMeasure := by
  let μ := exposureMeasure a b
  let ν := (guideCDF P δ hd hg).measure
  let V := fun u => parameterFraction u*z
  let F := fun p : ((ℝ×ℝ)×ℝ)×ℝ => (p.2+(x+p.1.1.1+p.1.1.2+V p.1.2))⁻¹
  let G := fun q : (ℝ×ℝ)×ℝ => ∫ y, F (q,y) ∂ν
  letI : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  letI : IsProbabilityMeasure ν := ⟨guide_measure_unit P δ hd hg⟩
  have hG₀ : 0 ≤ guideF P 0 := by rw [guideF_at_zero]; positivity
  have hy : ∀ᵐ y ∂ν, 0 ≤ y := by
    have ht : ∀ᵐ y ∂ν, guideF P 0 ≤ y := by
      rw [ae_iff]
      change ν (Ici (guideF P 0))ᶜ=0
      rw [compl_Ici]
      exact guide_measure_open_below P δ hd hg
    exact ht.mono (fun _ h => hG₀.trans h)
  have hQ : ∀ᵐ q : ℝ×ℝ ∂μ, 0 ≤ q.1 ∧ 0 ≤ q.2 :=
    (exposure_support_inner a b).mono (fun _ h => ⟨h.1.1.le,h.2.1.le⟩)
  have hV : Measurable V := by unfold V parameterFraction; fun_prop
  have hV₀ : ∀ᵐ u ∂parameterMeasure, 0 ≤ V u :=
    parameter_ae.mono (fun _ hu => mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.2 hu.2.le)) hz)
  have hFM : Measurable F := by unfold F V parameterFraction; fun_prop
  have hB (q : ℝ×ℝ) (u y : ℝ) (hq : 0 ≤ q.1 ∧ 0 ≤ q.2) (hu : 0 ≤ V u) (hy' : 0 ≤ y) :
      0 ≤ F ((q,u),y) ∧ F ((q,u),y) ≤ x⁻¹ := by
    have h : x ≤ y+(x+q.1+q.2+V u) := by linarith [hq.1,hq.2]
    exact ⟨inv_nonneg.2 (hx.trans_le h).le,inv_anti₀ hx h⟩
  have hI (q : ℝ×ℝ) (u : ℝ) (hq : 0 ≤ q.1 ∧ 0 ≤ q.2) (hu : 0 ≤ V u) :
      Integrable (fun y => F ((q,u),y)) ν := by
    refine (integrable_const x⁻¹).mono'
      (hFM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hy] with y hy'
    have H := hB q u y hq hu hy'
    rw [Real.norm_of_nonneg H.1]
    exact H.2
  have hf (q : ℝ×ℝ) (u : ℝ) (hq : 0 ≤ q.1 ∧ 0 ≤ q.2) (hu : 0 ≤ V u) :
      0 ≤ G (q,u) ∧ G (q,u) ≤ x⁻¹ := by
    have h₁ := integral_nonneg_of_ae (hy.mono (fun y hy' => (hB q u y hq hu hy').1))
    have h₂ := integral_mono_ae (hI q u hq hu) (integrable_const x⁻¹)
      (hy.mono (fun y hy' => (hB q u y hq hu hy').2))
    exact ⟨h₁,by simpa only [G,integral_const,probReal_univ,one_smul] using h₂⟩
  have hAE : ∀ᵐ qu ∂(μ.prod parameterMeasure), 0 ≤ qu.1.1 ∧ 0 ≤ qu.1.2 ∧ 0 ≤ V qu.2 := by
    have hSet : MeasurableSet {qu : (ℝ×ℝ)×ℝ | 0 ≤ qu.1.1 ∧ 0 ≤ qu.1.2 ∧ 0 ≤ V qu.2} :=
      (measurableSet_le measurable_const (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_le measurable_const (measurable_snd.comp measurable_fst)).inter
          (measurableSet_le measurable_const (hV.comp measurable_snd)))
    exact (Measure.ae_prod_iff_ae_ae hSet).2
      (hQ.mono (fun _ hq => hV₀.mono (fun _ hu => ⟨hq.1,hq.2,hu⟩)))
  have hGi : Integrable G (μ.prod parameterMeasure) := by
    refine (integrable_const x⁻¹).mono' hFM.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hAE] with qu hqu
    have H := hf qu.1 qu.2 ⟨hqu.1,hqu.2.1⟩ hqu.2.2
    rw [Real.norm_of_nonneg H.1]
    exact H.2
  have hpre : (∫ q, literalComplianceRadial P (x+q.1+q.2) z ∂μ) =
      ∫ q, ∫ u, G (q,u) ∂parameterMeasure ∂μ := by
    apply integral_congr_ae
    filter_upwards [hQ] with q hq
    exact literalComplianceRadial_stieltjes P δ (x+q.1+q.2) z hd hg
      (by linarith [hq.1,hq.2]) hz
  rw [hpre,integral_integral_swap hGi]
  apply integral_congr_ae
  filter_upwards [hV₀] with u hu
  let J := fun p : (ℝ×ℝ)×ℝ => F ((p.1,u),p.2)
  have hJM : Measurable J := hFM.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hJi : Integrable J (μ.prod ν) := by
    refine (integrable_const x⁻¹).mono' hJM.aestronglyMeasurable ?_
    have hSet : MeasurableSet {p : (ℝ×ℝ)×ℝ | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ 0 ≤ p.2} :=
      (measurableSet_le measurable_const (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_le measurable_const (measurable_snd.comp measurable_fst)).inter
          (measurableSet_le measurable_const measurable_snd))
    have hP := (Measure.ae_prod_iff_ae_ae hSet).2
      (hQ.mono (fun _ hq => hy.mono (fun _ hy' => ⟨hq.1,hq.2,hy'⟩)))
    filter_upwards [hP] with p hp
    have H := hB p.1 u p.2 ⟨hp.1,hp.2.1⟩ hu hp.2.2
    unfold J
    rw [Real.norm_of_nonneg H.1]
    exact H.2
  change (∫ q, ∫ y, J (q,y) ∂ν ∂μ) = _
  rw [integral_integral_swap hJi]
  apply integral_congr_ae
  filter_upwards with y
  unfold physicalRectangleCompliance J F V
  apply integral_congr_ae
  filter_upwards with q
  congr 1
  ring

#print axioms literalComplianceExposure_cdf_average
end SAQG.Full.Dynamics
