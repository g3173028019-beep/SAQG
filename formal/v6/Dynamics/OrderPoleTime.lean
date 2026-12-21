import Dynamics.OrderPairTime
import Dynamics.OrderVisible

/-! Integrate the true fixed-time covariance with the common
positive mass floor. This module keeps the pole's external uniform
fraction independent of the actual two-leg time weight. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

def pairTimeMarginal (P : SpectralPort ι) (t : ℝ) : ℝ :=
  ∫ u, pairTimeBias P.p P.mass t u ∂parameterMeasure

private theorem pairTimeWeight_joint_continuous (P : SpectralPort ι) :
    Continuous (fun tu : ℝ×ℝ => pairTimeBias P.p P.mass tu.1 tu.2) := by
  unfold pairTimeBias portTimeHeat
  fun_prop

private theorem subParameter_integrable {f : ℝ→ℝ} (hf : Continuous f) :
    Integrable f parameterMeasure := by
  unfold parameterMeasure
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private theorem parameterIntegral_restrict_bounds (f : ℝ→ℝ) (h : Continuous f) (C : ℝ)
    (h0 : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ f u)
    (hC : ∀ u ∈ Ioo (0:ℝ) 1, f u ≤ C) :
    0 ≤ ∫ u, f u ∂parameterMeasure ∧ (∫ u, f u ∂parameterMeasure) ≤ C := by
  have hf := subParameter_integrable h
  refine ⟨integral_nonneg_of_ae (parameter_ae.mono h0),?_⟩
  have H := integral_mono_ae hf (integrable_const C) (parameter_ae.mono hC)
  simpa only [integral_const,probReal_univ,one_smul] using H

theorem pairTimeMarginal_bounds (P : SpectralPort ι) (δ t : ℝ)
    (ht : 0 ≤ t) (hg : ∀ i, δ ≤ P.mass i) :
    0 ≤ pairTimeMarginal P t ∧ pairTimeMarginal P t ≤ Real.exp (-δ*t) :=
  parameterIntegral_restrict_bounds _ (pairTimeBias_continuous _ _ _) _
    (fun u hu => (pairTimeBias_mass_bound P δ t u ht ⟨hu.1.le,hu.2.le⟩ hg).1)
    (fun u hu => (pairTimeBias_mass_bound P δ t u ht ⟨hu.1.le,hu.2.le⟩ hg).2)

theorem pairTimeMarginal_measurable (P : SpectralPort ι) : Measurable (pairTimeMarginal P) :=
  ((pairTimeWeight_joint_continuous P).measurable.stronglyMeasurable.integral_prod_right').measurable

private theorem fractionProbe_bounds (t z u : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) (hu : u ∈ Ioo (0:ℝ) 1) :
    0 ≤ fractionProbe t z u ∧ fractionProbe t z u ≤ 1 := by
  have hU : 0 ≤ parameterFraction u := mul_nonneg hu.1.le (sub_nonneg.2 hu.2.le)
  unfold fractionProbe
  exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hz) ht) hU)⟩

private theorem orderExp_integrable (δ : ℝ) (hd : 0 < δ) :
    Integrable (fun t => Real.exp (-δ*t)) ringTime :=
  integrableOn_exp_mul_Ioi (a:= -δ) (neg_lt_zero.2 hd) 0

set_option maxHeartbeats 600000 in
theorem pairPoleTime_integrable (P : SpectralPort ι) (δ z : ℝ)
    (hd : 0 < δ) (hz : 0 ≤ z) (hg : ∀ i, δ ≤ P.mass i) :
    Integrable (fun t => (∫ u, pairTimeBias P.p P.mass t u*fractionProbe t z u ∂parameterMeasure)) ringTime ∧
      Integrable (fun t => pairTimeMarginal P t*(∫ u, fractionProbe t z u ∂parameterMeasure)) ringTime := by
  let W := fun tu : ℝ×ℝ => pairTimeBias P.p P.mass tu.1 tu.2
  let F := fun tu : ℝ×ℝ => fractionProbe tu.1 z tu.2
  have hW : Continuous W := pairTimeWeight_joint_continuous P
  have hF : Continuous F := by unfold F fractionProbe parameterFraction; fun_prop
  have hq : Measurable (fun t => ∫ u, fractionProbe t z u ∂parameterMeasure) :=
    hF.measurable.stronglyMeasurable.integral_prod_right'.measurable
  constructor
  · refine (orderExp_integrable δ hd).mono'
      ((hW.mul hF).measurable.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
    filter_upwards [ringTime_ae] with t ht
    have hc : Continuous (fun u => pairTimeBias P.p P.mass t u*fractionProbe t z u) := by
      unfold pairTimeBias portTimeHeat fractionProbe parameterFraction
      fun_prop
    have H0 (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
        0 ≤ pairTimeBias P.p P.mass t u * fractionProbe t z u := by
      have hw := pairTimeBias_mass_bound P δ t u ht.le ⟨hu.1.le,hu.2.le⟩ hg
      have hf := fractionProbe_bounds t z u ht.le hz hu
      exact mul_nonneg hw.1 hf.1
    have H1 (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
        pairTimeBias P.p P.mass t u * fractionProbe t z u ≤ Real.exp (-δ*t) := by
      have hw := pairTimeBias_mass_bound P δ t u ht.le ⟨hu.1.le,hu.2.le⟩ hg
      have hf := fractionProbe_bounds t z u ht.le hz hu
      calc
        _ ≤ pairTimeBias P.p P.mass t u := mul_le_of_le_one_right hw.1 hf.2
        _ ≤ _ := hw.2
    have hb := parameterIntegral_restrict_bounds (fun u => pairTimeBias P.p P.mass t u*fractionProbe t z u)
      hc (Real.exp (-δ*t)) H0 H1
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  · refine (orderExp_integrable δ hd).mono' ((pairTimeMarginal_measurable P).mul hq).aestronglyMeasurable ?_
    filter_upwards [ringTime_ae] with t ht
    have hWb := pairTimeMarginal_bounds P δ t ht.le hg
    have hc : Continuous (fun u => fractionProbe t z u) := by
      unfold fractionProbe parameterFraction
      fun_prop
    have hFb := parameterIntegral_restrict_bounds (fun u => fractionProbe t z u) hc 1
      (fun u hu => (fractionProbe_bounds t z u ht.le hz hu).1)
      (fun u hu => (fractionProbe_bounds t z u ht.le hz hu).2)
    rw [Real.norm_of_nonneg (mul_nonneg hWb.1 hFb.1)]
    exact (mul_le_of_le_one_right hWb.1 hFb.2).trans hWb.2

theorem actualLoadedPolePair_strict (S : SpectralPort ι) (c δ z : ℝ) (hc : 0 ≤ c)
    (hd : 0 < δ) (hz : 0 < z) (hg : ∀ i, δ ≤ S.mass i^2) (hs : baseVisibleSpread S) :
    actualPoleTimeResponse (loadedPort S c hc) z <
      (loadedFixedMeasure S c δ hc hd hg).response z := by
  let P := loadedPort S c hc
  have hV := loadedVisibleSpread_of_base S c hc hs
  obtain ⟨hA,hB⟩ := pairPoleTime_integrable P δ z hd hz.le (loaded_gap S c δ hc hg)
  let F := fun t => (∫ u, pairTimeBias P.p P.mass t u*fractionProbe t z u ∂parameterMeasure)-
    pairTimeMarginal P t*(∫ u, fractionProbe t z u ∂parameterMeasure)
  have hp : ∀ᵐ t ∂ringTime, 0 < F t := by
    filter_upwards [ringTime_ae] with t ht
    exact sub_pos.2 (actualLoadedPairFraction_exp_strict S c t z hc ht hz hV)
  have hS : Function.support F =ᵐ[ringTime] univ := by
    filter_upwards [hp] with t ht
    simp [Function.mem_support,ht.ne']
  have h : 0 < ∫ t, F t ∂ringTime := by
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h => h.le)) (hA.sub hB)).2
    rw [measure_congr hS,ringTime,Measure.restrict_apply_univ,Real.volume_Ioi]
    simp
  unfold F at h
  rw [integral_sub hA hB] at h
  have h' : actualPoleTimeResponse P z < actualPairTimeResponse P z := sub_pos.1 h
  rw [actualPairTime_eq_loaded S c δ z hc hd hz.le hg] at h'
  exact h'

/-- The independently uniform pole fraction equals its external
uniform average of the pair *mass mixture with a constant spectral
argument shift*. That shift is not inserted into the load. -/
theorem actualPoleTime_exact_independent (P : SpectralPort ι) (δ z : ℝ)
    (hd : 0 < δ) (hz : 0 ≤ z) (hg : ∀ i, δ ≤ P.mass i) :
    actualPoleTimeResponse P z =
      ∫ v, ∑ i, ∑ j, (P.p i*P.p j) *
        (∫ u, (mix u (P.mass j) (P.mass i)+parameterFraction v*z)⁻¹ ∂parameterMeasure)
        ∂parameterMeasure := by
  let H := fun tu : ℝ×ℝ => pairTimeMarginal P tu.1*fractionProbe tu.1 z tu.2
  have hQ : Measurable H := (pairTimeMarginal_measurable P).comp measurable_fst |>.mul (by
    unfold fractionProbe parameterFraction; fun_prop)
  have hI : Integrable H (ringTime.prod parameterMeasure) := by
    refine ((orderExp_integrable δ hd).comp_fst parameterMeasure).mono' hQ.aestronglyMeasurable ?_
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hQ.norm (by fun_prop))).2 ?_
    filter_upwards [ringTime_ae] with t ht
    filter_upwards [parameter_ae] with u hu
    have hw := pairTimeMarginal_bounds P δ t ht.le hg
    have hf := fractionProbe_bounds t z u ht.le hz hu
    unfold H
    rw [Real.norm_of_nonneg (mul_nonneg hw.1 hf.1)]
    exact (mul_le_of_le_one_right hw.1 hf.2).trans hw.2
  calc
    _ = ∫ t, ∫ v, H (t,v) ∂parameterMeasure ∂ringTime := by
      unfold actualPoleTimeResponse H pairTimeMarginal
      simp only [integral_const_mul]
    _ = ∫ v, ∫ t, H (t,v) ∂ringTime ∂parameterMeasure := integral_integral_swap hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [parameter_ae] with v hv
      let w := parameterFraction v*z
      have hw : 0 ≤ w := mul_nonneg (mul_nonneg hv.1.le (sub_nonneg.2 hv.2.le)) hz
      have HH := loadedFractionTime_transform P δ (fun _=>w) hd hg continuous_const (fun _ _=>hw)
      have he : (fun t => H (t,v)) =
          (fun t => ∫ u, pairTimeBias P.p P.mass t u * Real.exp (-t*w) ∂parameterMeasure) := by
        funext t
        unfold H pairTimeMarginal fractionProbe w
        rw [integral_mul_const,show -z*t*parameterFraction v = -t*(parameterFraction v*z) by ring]
      rw [he,HH]

#print axioms actualLoadedPolePair_strict
#print axioms actualPoleTime_exact_independent
end SAQG.Full.Dynamics
