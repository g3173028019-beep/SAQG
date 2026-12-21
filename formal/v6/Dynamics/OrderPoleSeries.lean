import Dynamics.OrderPoleMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The raw audited time moments really are the gapped series
coefficients of the pole and pair kernels: nonnegative gapped
spectral weights produce an absolute exponential majorant
uniform in the complete Feynman fraction. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal Nat
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

private theorem physicalChart_ae :
    ∀ᵐ r ∂(ringTime.prod parameterMeasure), 0 < r.1 ∧ r.2 ∈ Ioo (0:ℝ) 1 :=
  (Measure.ae_prod_iff_ae_ae ((measurableSet_Ioi (a:=(0:ℝ))).prod (measurableSet_Ioo (a:=(0:ℝ)) (b:=1)))).2
    (ringTime_ae.mono (fun _ ht => parameter_ae.mono (fun _ hu => ⟨ht,hu⟩)))

private theorem chart_eff_time (t u : ℝ) (ht : 0 ≤ t) (hu : u ∈ Ioo (0:ℝ) 1) :
    0 ≤ t*parameterFraction u ∧ t*parameterFraction u ≤ t := by
  have hU : 0 ≤ parameterFraction u := mul_nonneg hu.1.le (sub_nonneg.2 hu.2.le)
  have hU' : parameterFraction u ≤ 1 := by
    unfold parameterFraction
    exact (mul_le_of_le_one_right hu.1.le (by linarith [hu.1])).trans hu.2.le
  exact ⟨mul_nonneg ht hU,mul_le_of_le_one_right ht hU'⟩

private theorem chart_exp_integrable (d : ℝ) (hd : 0 < d) :
    Integrable (fun t => Real.exp (-d*t)) ringTime :=
  integrableOn_exp_mul_Ioi (a:= -d) (neg_lt_zero.2 hd) 0

private theorem weightedChart_series (W : ℝ×ℝ → ℝ) (δ z : ℝ) (hW : Measurable W)
    (hWB : ∀ᵐ r ∂(ringTime.prod parameterMeasure), 0 ≤ W r ∧ W r ≤ Real.exp (-δ*r.1))
    (hz : (abs z) < δ) :
    HasSum (fun n : ℕ => ((-z)^n/(n)!)*(∫ r, W r*fractionTimePower r.1 n r.2 ∂(ringTime.prod parameterMeasure)))
      (∫ r, W r*fractionProbe r.1 z r.2 ∂(ringTime.prod parameterMeasure)) := by
  let μ := ringTime.prod parameterMeasure
  let τ := fun r : ℝ×ℝ => r.1*parameterFraction r.2
  let F := fun n (r : ℝ×ℝ) => W r*((-z*τ r)^n/(n)!)
  let B := fun n (r : ℝ×ℝ) => Real.exp (-δ*r.1)*(((abs z)*r.1)^n/(n)!)
  have hτ : Measurable τ := by unfold τ parameterFraction; fun_prop
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) μ := by unfold F; fun_prop
  have hFB (n : ℕ) : ∀ᵐ r ∂μ, ‖F n r‖ ≤ B n r := by
    filter_upwards [physicalChart_ae,hWB] with r hr hw
    have hT := chart_eff_time r.1 r.2 hr.1.le hr.2
    have hA := mul_le_mul_of_nonneg_left hT.2 (abs_nonneg z)
    have hp : 0 ≤ (abs z)*τ r := mul_nonneg (abs_nonneg _) hT.1
    have hp' := pow_le_pow_left₀ hp hA n
    have hN : 0 ≤ (↑((n)!):ℝ) := Nat.cast_nonneg _
    unfold F B
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw.1,abs_div,abs_pow,abs_mul,abs_neg,
      abs_of_nonneg hT.1,abs_of_nonneg hN]
    exact mul_le_mul hw.2 (div_le_div_of_nonneg_right hp' hN)
      (div_nonneg (pow_nonneg hp _) hN) (Real.exp_nonneg _)
  have hBS (r : ℝ×ℝ) : HasSum (fun n => B n r) (Real.exp (-(δ-(abs z))*r.1)) := by
    have H := (NormedSpace.expSeries_div_hasSum_exp ((abs z)*r.1)).mul_left (Real.exp (-δ*r.1))
    rw [← Real.exp_eq_exp_ℝ,← Real.exp_add] at H
    convert H using 1
    congr 1
    ring
  have hBI : Integrable (fun r => ∑' n, B n r) μ := by
    simp_rw [fun r => (hBS r).tsum_eq]
    exact (chart_exp_integrable (δ-(abs z)) (sub_pos.2 hz)).comp_fst parameterMeasure
  have hFS (r : ℝ×ℝ) : HasSum (fun n => F n r) (W r*fractionProbe r.1 z r.2) := by
    have H := (NormedSpace.expSeries_div_hasSum_exp (-z*τ r)).mul_left (W r)
    rw [← Real.exp_eq_exp_ℝ] at H
    unfold F fractionProbe τ at *
    convert H using 1
    congr 1
    ring
  have h := hasSum_integral_of_dominated_convergence B hFm hFB
    (Eventually.of_forall (fun r => (hBS r).summable)) hBI (Eventually.of_forall hFS)
  have hEq (n : ℕ) : (∫ r, F n r ∂μ) =
      ((-z)^n/(n)!)*(∫ r, W r*fractionTimePower r.1 n r.2 ∂μ) := by
    have hd (r : ℝ×ℝ) : F n r=((-z)^n/(n)!)*(W r*fractionTimePower r.1 n r.2) := by
      unfold F τ fractionTimePower
      rw [mul_pow]
      ring
    simp_rw [hd,integral_const_mul]
  simp_rw [hEq] at h
  exact h

private theorem chart_effect_integrable (W : ℝ×ℝ → ℝ) (δ z : ℝ)
    (hW : Measurable W) (hz : (abs z) < δ)
    (hWB : ∀ᵐ r ∂(ringTime.prod parameterMeasure), 0 ≤ W r ∧ W r ≤ Real.exp (-δ*r.1)) :
    Integrable (fun r => W r*fractionProbe r.1 z r.2) (ringTime.prod parameterMeasure) := by
  have hF : Continuous (fun r : ℝ×ℝ => fractionProbe r.1 z r.2) := by unfold fractionProbe parameterFraction; fun_prop
  refine ((chart_exp_integrable (δ-(abs z)) (sub_pos.2 hz)).comp_fst parameterMeasure).mono'
    (hW.mul hF.measurable).aestronglyMeasurable ?_
  filter_upwards [physicalChart_ae,hWB] with r hr hWb
  have hT := chart_eff_time r.1 r.2 hr.1.le hr.2
  have hz' : -z ≤ (abs z) := neg_le_abs _
  have hA : -z*(r.1*parameterFraction r.2) ≤ (abs z)*r.1 :=
    (mul_le_mul_of_nonneg_right hz' hT.1).trans (mul_le_mul_of_nonneg_left hT.2 (abs_nonneg _))
  unfold fractionProbe
  rw [Real.norm_of_nonneg (mul_nonneg hWb.1 (Real.exp_nonneg _))]
  calc
    _ ≤ Real.exp (-δ*r.1)*Real.exp ((abs z)*r.1) :=
      mul_le_mul hWb.2 (Real.exp_le_exp.2 (by simpa [mul_assoc] using hA))
        (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem chart_effect_power_integrable (W : ℝ×ℝ → ℝ) (δ : ℝ)
    (hW : Measurable W) (hd : 0 < δ) (n : ℕ)
    (hWB : ∀ᵐ r ∂(ringTime.prod parameterMeasure), 0 ≤ W r ∧ W r ≤ Real.exp (-δ*r.1)) :
    Integrable (fun r => W r*fractionTimePower r.1 n r.2) (ringTime.prod parameterMeasure) := by
  have h₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hn : -1 < (n:ℝ) := by linarith
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(n:ℝ)) (b:=δ) hn one_pos hd
  have hI : Integrable (fun t => Real.exp (-δ*t)*t^n) ringTime := by
    simpa only [ringTime,IntegrableOn,Real.rpow_one,Real.rpow_natCast,mul_comm] using H
  have hF : Continuous (fun r : ℝ×ℝ => fractionTimePower r.1 n r.2) := by
    unfold fractionTimePower parameterFraction
    fun_prop
  refine (hI.comp_fst parameterMeasure).mono' (hW.mul hF.measurable).aestronglyMeasurable ?_
  filter_upwards [physicalChart_ae,hWB] with r hr hw
  have hT := chart_eff_time r.1 r.2 hr.1.le hr.2
  unfold fractionTimePower
  rw [Real.norm_of_nonneg (mul_nonneg hw.1 (pow_nonneg hT.1 _))]
  exact mul_le_mul hw.2 (pow_le_pow_left₀ hT.1 hT.2 n) (pow_nonneg hT.1 _) (Real.exp_nonneg _)

theorem actualPair_pole_power_series (P : SpectralPort ι) (δ z : ℝ)
    (hd : 0 < δ) (hz : (abs z) < δ) (hg : ∀ i, δ ≤ P.mass i) :
    (HasSum (fun n : ℕ => ((-z)^n/(n)!)*pairTimeMoment P n) (actualPairTimeResponse P z)) ∧
    (HasSum (fun n : ℕ => ((-z)^n/(n)!)*poleTimeMoment P n) (actualPoleTimeResponse P z)) := by
  let W := fun r : ℝ×ℝ => pairTimeBias P.p P.mass r.1 r.2
  let V := fun r : ℝ×ℝ => pairTimeMarginal P r.1
  have hW : Measurable W := by unfold W pairTimeBias portTimeHeat; fun_prop
  have hV : Measurable V := (pairTimeMarginal_measurable P).comp measurable_fst
  have hWB : ∀ᵐ r ∂(ringTime.prod parameterMeasure), 0 ≤ W r ∧ W r ≤ Real.exp (-δ*r.1) :=
    physicalChart_ae.mono (fun r hr => pairTimeBias_mass_bound P δ r.1 r.2 hr.1.le ⟨hr.2.1.le,hr.2.2.le⟩ hg)
  have hVB : ∀ᵐ r ∂(ringTime.prod parameterMeasure), 0 ≤ V r ∧ V r ≤ Real.exp (-δ*r.1) :=
    physicalChart_ae.mono (fun r hr => pairTimeMarginal_bounds P δ r.1 hr.1.le hg)
  have hp := weightedChart_series W δ z hW hWB hz
  have hq := weightedChart_series V δ z hV hVB hz
  have hpM (n : ℕ) : (∫ r, W r*fractionTimePower r.1 n r.2 ∂(ringTime.prod parameterMeasure)) =
      pairTimeMoment P n := integral_prod _ (chart_effect_power_integrable W δ hW hd n hWB)
  have hqM (n : ℕ) : (∫ r, V r*fractionTimePower r.1 n r.2 ∂(ringTime.prod parameterMeasure)) =
      poleTimeMoment P n := by
    rw [integral_prod _ (chart_effect_power_integrable V δ hV hd n hVB)]
    simp only [V,integral_const_mul,poleTimeMoment]
  have hpR : (∫ r, W r*fractionProbe r.1 z r.2 ∂(ringTime.prod parameterMeasure)) =
      actualPairTimeResponse P z := integral_prod _ (chart_effect_integrable W δ z hW hz hWB)
  have hqR : (∫ r, V r*fractionProbe r.1 z r.2 ∂(ringTime.prod parameterMeasure)) =
      actualPoleTimeResponse P z := by
    rw [integral_prod _ (chart_effect_integrable V δ z hV hz hVB)]
    simp only [V,integral_const_mul,actualPoleTimeResponse,pairTimeMarginal]
  simp_rw [hpM,hpR] at hp
  simp_rw [hqM,hqR] at hq
  exact ⟨hp,hq⟩

#print axioms actualPair_pole_power_series
end SAQG.Full.Dynamics
