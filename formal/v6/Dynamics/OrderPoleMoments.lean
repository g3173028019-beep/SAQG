import Dynamics.OrderPoleTime
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! All strictly positive moments of the physical effective time in
the pair chart versus the independent pole chart. The gap bounds all
moments by a gamma envelope. The common dimensional calibration
factor is intentionally kept separate. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

def pairTimeMoment (P : SpectralPort ι) (n : ℕ) : ℝ :=
  ∫ t, (∫ u, pairTimeBias P.p P.mass t u*fractionTimePower t n u ∂parameterMeasure) ∂ringTime

def poleTimeMoment (P : SpectralPort ι) (n : ℕ) : ℝ :=
  ∫ t, pairTimeMarginal P t*(∫ u, fractionTimePower t n u ∂parameterMeasure) ∂ringTime

private theorem powerParameter_bounds (f : ℝ→ℝ) (h : Continuous f) (C : ℝ)
    (h0 : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ f u)
    (hC : ∀ u ∈ Ioo (0:ℝ) 1, f u ≤ C) :
    0 ≤ ∫ u, f u ∂parameterMeasure ∧ (∫ u, f u ∂parameterMeasure) ≤ C := by
  have hf : Integrable f parameterMeasure :=
    (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨integral_nonneg_of_ae (parameter_ae.mono h0),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae hf (integrable_const C) (parameter_ae.mono hC)

private theorem fractionPower_bounds (t u : ℝ) (n : ℕ) (ht : 0 ≤ t) (hu : u ∈ Ioo (0:ℝ) 1) :
    0 ≤ fractionTimePower t n u ∧ fractionTimePower t n u ≤ t^n := by
  have hU : 0 ≤ parameterFraction u := mul_nonneg hu.1.le (sub_nonneg.2 hu.2.le)
  have hu₁ : parameterFraction u ≤ 1 := by
    unfold parameterFraction
    calc
      u*(1-u) ≤ u*1 := mul_le_mul_of_nonneg_left (by linarith [hu.1]) hu.1.le
      _ ≤ _ := by simpa using hu.2.le
  unfold fractionTimePower
  exact ⟨pow_nonneg (mul_nonneg ht hU) _,pow_le_pow_left₀ (mul_nonneg ht hU)
    (mul_le_of_le_one_right ht hu₁) n⟩

private theorem orderPower_integrable (δ : ℝ) (n : ℕ) (hd : 0 < δ) :
    Integrable (fun t => Real.exp (-δ*t)*t^n) ringTime := by
  have h₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hn : -1 < (n:ℝ) := by linarith
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p:=1) (s:=(n:ℝ)) (b:=δ) hn one_pos hd
  simpa only [ringTime,IntegrableOn,Real.rpow_one,Real.rpow_natCast,mul_comm] using H

set_option maxHeartbeats 900000 in
theorem pairPolePower_integrable (P : SpectralPort ι) (δ : ℝ) (n : ℕ)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ P.mass i) :
    Integrable (fun t => (∫ u, pairTimeBias P.p P.mass t u*fractionTimePower t n u ∂parameterMeasure)) ringTime ∧
      Integrable (fun t => pairTimeMarginal P t*(∫ u, fractionTimePower t n u ∂parameterMeasure)) ringTime := by
  let W := fun tu : ℝ×ℝ => pairTimeBias P.p P.mass tu.1 tu.2
  let F := fun tu : ℝ×ℝ => fractionTimePower tu.1 n tu.2
  have hW : Continuous W := by unfold W pairTimeBias portTimeHeat; fun_prop
  have hF : Continuous F := by unfold F fractionTimePower parameterFraction; fun_prop
  have hq : Measurable (fun t => ∫ u, fractionTimePower t n u ∂parameterMeasure) :=
    hF.measurable.stronglyMeasurable.integral_prod_right'.measurable
  constructor
  · refine (orderPower_integrable δ n hd).mono'
      ((hW.mul hF).measurable.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
    filter_upwards [ringTime_ae] with t ht
    have hc : Continuous (fun u => pairTimeBias P.p P.mass t u*fractionTimePower t n u) := by
      unfold pairTimeBias portTimeHeat fractionTimePower parameterFraction
      fun_prop
    have hb := powerParameter_bounds _ hc (Real.exp (-δ*t)*t^n)
      (fun u hu => mul_nonneg (pairTimeBias_mass_bound P δ t u ht.le ⟨hu.1.le,hu.2.le⟩ hg).1
        (fractionPower_bounds t u n ht.le hu).1)
      (fun u hu => mul_le_mul (pairTimeBias_mass_bound P δ t u ht.le ⟨hu.1.le,hu.2.le⟩ hg).2
        (fractionPower_bounds t u n ht.le hu).2 (fractionPower_bounds t u n ht.le hu).1 (Real.exp_pos _).le)
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  · refine (orderPower_integrable δ n hd).mono' ((pairTimeMarginal_measurable P).mul hq).aestronglyMeasurable ?_
    filter_upwards [ringTime_ae] with t ht
    have hWb := pairTimeMarginal_bounds P δ t ht.le hg
    have hc : Continuous (fun u => fractionTimePower t n u) := by
      unfold fractionTimePower parameterFraction
      fun_prop
    have hFb := powerParameter_bounds _ hc (t^n)
      (fun u hu => (fractionPower_bounds t u n ht.le hu).1)
      (fun u hu => (fractionPower_bounds t u n ht.le hu).2)
    rw [Real.norm_of_nonneg (mul_nonneg hWb.1 hFb.1)]
    exact mul_le_mul hWb.2 hFb.2 hFb.1 (Real.exp_pos _).le

theorem actualLoadedPolePair_moment_strict (S : SpectralPort ι) (c δ : ℝ)
    (n : ℕ) (hc : 0 ≤ c) (hd : 0 < δ) (hn : n ≠ 0)
    (hg : ∀ i, δ ≤ S.mass i^2) (hs : baseVisibleSpread S) :
    pairTimeMoment (loadedPort S c hc) n < poleTimeMoment (loadedPort S c hc) n := by
  let P := loadedPort S c hc
  have hV := loadedVisibleSpread_of_base S c hc hs
  obtain ⟨hA,hB⟩ := pairPolePower_integrable P δ n hd (loaded_gap S c δ hc hg)
  let F := fun t => pairTimeMarginal P t*(∫ u, fractionTimePower t n u ∂parameterMeasure)-
    (∫ u, pairTimeBias P.p P.mass t u*fractionTimePower t n u ∂parameterMeasure)
  have hp : ∀ᵐ t ∂ringTime, 0 < F t := by
    filter_upwards [ringTime_ae] with t ht
    exact sub_pos.2 (actualLoadedPairFraction_moment_strict S c t n hc ht hn hV)
  have hS : Function.support F =ᵐ[ringTime] univ := by
    filter_upwards [hp] with t ht
    simp [Function.mem_support,ht.ne']
  have h : 0 < ∫ t, F t ∂ringTime := by
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h => h.le)) (hB.sub hA)).2
    rw [measure_congr hS,ringTime,Measure.restrict_apply_univ,Real.volume_Ioi]
    simp
  unfold F at h
  rw [integral_sub hB hA] at h
  exact sub_pos.1 h

#print axioms actualLoadedPolePair_moment_strict
end SAQG.Full.Dynamics
