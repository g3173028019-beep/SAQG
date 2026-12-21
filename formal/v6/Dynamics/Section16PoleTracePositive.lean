import Dynamics.Section16RampMeasure
import Dynamics.Section16ScalarCut
import Dynamics.Section16PoleOnset
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Original §16 pole:rho = pole:positive: the actual four-corner trace
of the square-root onset primitive equals the positive collective gap
average. The threshold singularity is integrated, not replaced by a
hypothesis about differentiating a chosen eigenbasis. -/
namespace SAQG.Full.Dynamics.Section16PoleTracePositive
open MeasureTheory Set Filter SAQG.Quantum
open SAQG.Full.Dynamics.Section16PoleOnset SAQG.Full.Dynamics.Section16RampHeat
open SAQG.Full.Dynamics.Section16RampIdentity SAQG.Full.Dynamics.Section16RampMeasure
open SAQG.Full.Dynamics.Section16ScalarCut SAQG.Full.Dynamics.Section16StaticTrace
open scoped Interval ENNReal
noncomputable section
set_option maxHeartbeats 1300000

private theorem cut_on_ramp_interval (D d U m : ℝ) (hd : d≤m) (hU : m≤U) :
    IntegrableOn (fun y=>ramp m y*cut D y) (Icc d U) ∧
      (∫ y in Icc d U, ramp m y*cut D y)=(∫ y in d..m, (m-y)*cut D y) := by
  let f := fun y=>ramp m y*cut D y
  have h1 (y : ℝ) (hy : y∈uIcc d m) : f y=(m-y)*cut D y := by
    rw [uIcc_of_le hd] at hy
    simp only [f,ramp,max_eq_left (sub_nonneg.mpr hy.2)]
  have h2 (y : ℝ) (hy : y∈uIcc m U) : f y=0 := by
    rw [uIcc_of_le hU] at hy
    simp only [f,ramp,max_eq_right (sub_nonpos.mpr hy.1),zero_mul]
  have hI₁ : IntervalIntegrable f volume d m := ((cut_weighted_core D d m hd).1).congr_uIoo
    (fun y hy=>(h1 y (uIoo_subset_uIcc_self hy)).symm)
  have hI₂ : IntervalIntegrable f volume m U := (intervalIntegrable_const (c:=(0:ℝ))).congr_uIoo
    (fun y hy=>(h2 y (uIoo_subset_uIcc_self hy)).symm)
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (hd.trans hU)).1 (hI₁.trans hI₂),?_⟩
  change (∫ y in Icc d U, f y)=_
  rw [← restrict_Ioc_eq_restrict_Icc,← intervalIntegral.integral_of_le (hd.trans hU),
    ← intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂,
    intervalIntegral.integral_congr h1,intervalIntegral.integral_congr h2,
    intervalIntegral.integral_zero,add_zero]

theorem phi_equals_sqrt_scaled_opening (s y : ℝ) (hs : 0<s) :
    phi s y = Real.sqrt s/(12*Real.pi)*opening (s/4) y := by
  by_cases h : 4*y<s
  · have hD : 0<s/4-y := by linarith
    have he : s-4*y=4*(s/4-y) := by ring
    rw [phi_open s y hs h,opening,max_eq_left hD.le,he,Real.mul_rpow (by norm_num) hD.le]
    have H : (4:ℝ)^((3:ℝ)/2)=8 := by
      rw [Real.rpow_div_two_eq_sqrt _ (by norm_num)]
      norm_num [Real.rpow_natCast]
    rw [H]
    field_simp [Real.pi_ne_zero]
    norm_num
  · have hn : s≤4*y := le_of_not_gt h
    rw [phi_zero s y hs hn,opening,max_eq_right (by linarith : s/4-y≤0),
      Real.zero_rpow (by norm_num : ((3:ℝ)/2)≠0),mul_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem traceOpening_formula (S : SpectralPort ι) (c D d U : ℝ) (hc : 0≤c)
    (hd : ∀ i, d≤(loadedPort S c hc).mass i)
    (hU : ∀ i, (loadedPort S c hc).mass i≤U) :
    (∑ i, opening D ((loadedPort S c hc).mass i)) =
      (Fintype.card ι : ℝ)*opening D d-
      (3/2:ℝ)*Real.sqrt (max (D-d) 0)*((∑ i, S.mass i^2)+c-(Fintype.card ι : ℝ)*d)+
      (3/4:ℝ)*(∫ y in Icc d U, traceRamp S c hc y*cut D y) := by
  let m := (loadedPort S c hc).mass
  have h (i : ι) : opening D (m i) =
      opening D d-(3/2:ℝ)*Real.sqrt (max (D-d) 0)*(m i-d)+
        (3/4:ℝ)*(∫ y in Icc d U, ramp (m i) y*cut D y) := by
    rw [(cut_on_ramp_interval D d U (m i) (hd i) (hU i)).2]
    exact cut_weighted_primitive D d (m i) (hd i)
  have hI (i : ι) : IntegrableOn (fun y=>ramp (m i) y*cut D y) (Icc d U) :=
    (cut_on_ramp_interval D d U (m i) (hd i) (hU i)).1
  unfold traceRamp
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _=>hI i)]
  change (∑ i, opening D (m i))=_
  simp_rw [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  dsimp only [m]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    loaded_trace_affine S c hc]

theorem actual_four_corner_opening_positive_average (S : SpectralPort ι) (x a b δ D : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0≤δ) (hg : ∀ i, δ≤S.mass i^2) :
    (∑ i, opening D ((loadedPort S (x+a+b) (by positivity)).mass i))+
    (∑ i, opening D ((loadedPort S x hx).mass i))-
    (∑ i, opening D ((loadedPort S (x+a) (by positivity)).mass i))-
    (∑ i, opening D ((loadedPort S (x+b) (by positivity)).mass i)) =
      (3/4:ℝ)*(∫ y, cut D y ∂axialGapMeasure S x a b) := by
  let U := upperGap S (x+a+b)
  let F (c : ℝ) (hc : 0≤c) := fun y=>traceRamp S c hc y*cut D y
  have hFi (c : ℝ) (hc : 0≤c) (hcU : c≤x+a+b) :
      IntegrableOn (F c hc) (Icc δ U) := by
    unfold F traceRamp
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ (fun i _=>(cut_on_ramp_interval D δ U _ (loaded_gap S c δ hc hg i)
      (actual_exposure_ceiling S hc hcU i)).1)
  obtain ⟨hν,hr⟩ := actual_gap_measure_is_ramp S x a b δ hx ha hb hd hg
  have hν' : axialGapMeasure S x a b = rampPart δ U (traceRampRectangle S x a b hx ha hb) := hν
  rw [hν']
  unfold rampPart
  have hR : Measurable (fun y=>ENNReal.ofReal (traceRampRectangle S x a b hx ha hb y)) :=
    ENNReal.measurable_ofReal.comp (traceRampRectangle_continuous S x a b hx ha hb).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hR (by filter_upwards with y; exact ENNReal.ofReal_lt_top)]
  have hC : (∫ y in Icc δ U, (ENNReal.ofReal (traceRampRectangle S x a b hx ha hb y)).toReal • cut D y) =
      ∫ y in Icc δ U, traceRampRectangle S x a b hx ha hb y*cut D y := by
    apply integral_congr_ae
    filter_upwards [hr] with y hy
    rw [ENNReal.toReal_ofReal hy,smul_eq_mul]
  rw [hC]
  have hxa : 0≤x+a := by positivity
  have hxb : 0≤x+b := by positivity
  have hxab : 0≤x+a+b := by positivity
  have hCx : x≤x+a+b := by linarith
  have hCa : x+a≤x+a+b := by linarith
  have hCb : x+b≤x+a+b := by linarith
  have he : (fun y=>traceRampRectangle S x a b hx ha hb y*cut D y) =
    F (x+a+b) hxab+F x hx-F (x+a) hxa-F (x+b) hxb := by
    funext y
    simp only [traceRampRectangle,F,Pi.add_apply,Pi.sub_apply]
    ring
  rw [he]
  change _=(3/4:ℝ)*(∫ y in Icc δ U,
    F (x+a+b) hxab y+F x hx y-F (x+a) hxa y-F (x+b) hxb y)
  have h₁ := integral_sub (((hFi _ hxab le_rfl).add (hFi _ hx hCx)).sub (hFi _ hxa hCa)) (hFi _ hxb hCb)
  have h₂ := integral_sub ((hFi _ hxab le_rfl).add (hFi _ hx hCx)) (hFi _ hxa hCa)
  have h₃ := integral_add (hFi _ hxab le_rfl) (hFi _ hx hCx)
  simp only [Pi.sub_apply,Pi.add_apply] at h₁ h₂
  rw [h₁,h₂,h₃]
  rw [traceOpening_formula S (x+a+b) D δ U hxab (loaded_gap S _ δ _ hg)
      (actual_exposure_ceiling S hxab le_rfl),
    traceOpening_formula S x D δ U hx (loaded_gap S _ δ _ hg) (actual_exposure_ceiling S hx hCx),
    traceOpening_formula S (x+a) D δ U hxa (loaded_gap S _ δ _ hg) (actual_exposure_ceiling S hxa hCa),
    traceOpening_formula S (x+b) D δ U hxb (loaded_gap S _ δ _ hg) (actual_exposure_ceiling S hxb hCb)]
  dsimp only [F]
  ring

theorem original_pole_absorption_positive_average (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0≤δ) (hs : 0<s) (hg : ∀ i, δ≤S.mass i^2) :
    poleTraceDensity S M x a b hx ha hb s =
      (M*Real.sqrt s/(16*Real.pi))*(∫ y, cut (s/4) y ∂axialGapMeasure S x a b) := by
  unfold poleTraceDensity traceWeight
  simp_rw [phi_equals_sqrt_scaled_opening s _ hs,← Finset.mul_sum]
  have H := actual_four_corner_opening_positive_average S x a b δ (s/4) hx ha hb hd hg
  calc
    _ = (M*Real.sqrt s/(12*Real.pi))*
      ((∑ i, opening (s/4) ((loadedPort S (x+a+b) (by positivity)).mass i))+
       (∑ i, opening (s/4) ((loadedPort S x hx).mass i))-
       (∑ i, opening (s/4) ((loadedPort S (x+a) (by positivity)).mass i))-
       (∑ i, opening (s/4) ((loadedPort S (x+b) (by positivity)).mass i))) := by ring
    _ = _ := by
      rw [H]
      field_simp [Real.pi_ne_zero]
      ring

theorem actual_collective_cut_integrable (S : SpectralPort ι) (x a b δ D : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0≤δ) (hg : ∀ i, δ≤S.mass i^2) :
    Integrable (cut D) (axialGapMeasure S x a b) := by
  let U := upperGap S (x+a+b)
  let r := traceRampRectangle S x a b hx ha hb
  obtain ⟨hν,hr⟩ := actual_gap_measure_is_ramp S x a b δ hx ha hb hd hg
  have hν' : axialGapMeasure S x a b=rampPart δ U r := hν
  rw [hν']
  let F (c : ℝ) (hc : 0≤c) := fun y=>traceRamp S c hc y*cut D y
  have hFi (c : ℝ) (hc : 0≤c) (hcU : c≤x+a+b) :
      IntegrableOn (F c hc) (Icc δ U) := by
    unfold F traceRamp
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ (fun i _=>(cut_on_ramp_interval D δ U _ (loaded_gap S c δ hc hg i)
      (actual_exposure_ceiling S hc hcU i)).1)
  have hR : Measurable (fun y=>ENNReal.ofReal (r y)) :=
    ENNReal.measurable_ofReal.comp (traceRampRectangle_continuous S x a b hx ha hb).measurable
  unfold rampPart
  apply (integrable_withDensity_iff_integrable_smul' hR
    (by filter_upwards with y; exact ENNReal.ofReal_lt_top)).2
  have hxa : 0≤x+a := by positivity
  have hxb : 0≤x+b := by positivity
  have hxab : 0≤x+a+b := by positivity
  have I := (((hFi _ hxab le_rfl).add (hFi _ hx (by linarith))).sub
    (hFi _ hxa (by linarith))).sub (hFi _ hxb (by linarith))
  refine I.congr ?_
  filter_upwards [hr] with y hy
  have hy' : 0≤r y := hy
  change (F (x+a+b) hxab+F x hx-F (x+a) hxa-F (x+b) hxb) y=
    (ENNReal.ofReal (r y)).toReal • cut D y
  rw [ENNReal.toReal_ofReal hy']
  simp only [Pi.sub_apply,Pi.add_apply,smul_eq_mul,F,r,traceRampRectangle]
  ring

#print axioms phi_equals_sqrt_scaled_opening
#print axioms actual_four_corner_opening_positive_average
#print axioms original_pole_absorption_positive_average
#print axioms actual_collective_cut_integrable
end
end SAQG.Full.Dynamics.Section16PoleTracePositive
