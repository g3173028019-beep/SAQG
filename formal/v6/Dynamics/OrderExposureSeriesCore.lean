import Dynamics.OrderPoleSeries
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars

/-! Positive-side uniqueness, measurable extraction by divided differences,
and uniform absolute summation. No choice of a smoothly or measurably
varying eigenbasis is needed in the full exposure. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace SAQG.Full.Dynamics

private def alternatingCoefficients (C : ℕ → ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  .ofScalars ℝ (fun n => (-1 : ℝ)^n*C n)

private theorem alternatingCoefficients_apply (C : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    alternatingCoefficients C n (fun _ => z) = (-z)^n*C n := by
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  simp only [alternatingCoefficients,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul]
  rw [show -z = (-1)*z by ring,mul_pow]
  ring

private theorem alternating_radius (C : ℕ → ℝ) (r : ℝ) (hr : 0 < r)
    (h : Summable (fun n => (-r)^n*C n)) : 0 < (alternatingCoefficients C).radius := by
  have h' : Summable (fun n => alternatingCoefficients C n (fun _ => r)) := by
    simpa only [alternatingCoefficients_apply] using h
  have he (n : ℕ) : ‖alternatingCoefficients C n (fun _ => r)‖ =
      ‖alternatingCoefficients C n‖ * (‖r‖₊ : ℝ)^n := by
    rw [alternatingCoefficients_apply,alternatingCoefficients,FormalMultilinearSeries.ofScalars_norm]
    simp [norm_mul,norm_pow,mul_comm]
  have ht : Tendsto (fun n => ‖alternatingCoefficients C n‖ * (‖r‖₊ : ℝ)^n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,he,norm_zero] using tendsto_norm.comp h'.tendsto_atTop_zero
  have H := (alternatingCoefficients C).le_radius_of_tendsto ht
  have hr' : (0:ℝ≥0∞) < ‖r‖₊ := by simpa [ENNReal.coe_pos,nnNorm_pos] using hr.ne'
  exact hr'.trans_le H

/-- Real positive-axis data, including an open right neighborhood, already
determine all alternating coefficients. The analytic extensions are the
series themselves; no continuation of a physical response is assumed. -/
theorem positive_series_coefficients_unique (C D : ℕ → ℝ) (f : ℝ → ℝ)
    (r : ℝ) (hr : 0 < r)
    (hC : ∀ z ∈ Ioo 0 r, HasSum (fun n => (-z)^n*C n) (f z))
    (hD : ∀ z ∈ Ioo 0 r, HasSum (fun n => (-z)^n*D n) (f z)) : C = D := by
  let p := alternatingCoefficients C
  let q := alternatingCoefficients D
  have hR : r/2 ∈ Ioo (0:ℝ) r := ⟨by positivity,by linarith⟩
  have hp : 0 < p.radius := alternating_radius C _ hR.1 (hC _ hR).summable
  have hq : 0 < q.radius := alternating_radius D _ hR.1 (hD _ hR).summable
  have hP := (p.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt
  have hQ := (q.hasFPowerSeriesOnBall hq).hasFPowerSeriesAt
  have H : ∀ᶠ z in 𝓝 (0:ℝ), z ∈ Metric.eball 0 p.radius ∧ z ∈ Metric.eball 0 q.radius ∧ z < r :=
    Filter.Eventually.and (Metric.eball_mem_nhds 0 hp)
      (Filter.Eventually.and (Metric.eball_mem_nhds 0 hq) (Iio_mem_nhds hr))
  have HH : ∀ᶠ z in 𝓝[>] (0:ℝ), p.sum z = q.sum z := by
    filter_upwards [H.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz₀
    have hf := hC z ⟨hz₀,hz.2.2⟩
    have hg := hD z ⟨hz₀,hz.2.2⟩
    unfold FormalMultilinearSeries.sum
    simp only [p,q,alternatingCoefficients_apply]
    exact hf.tsum_eq.trans hg.tsum_eq.symm
  have hFreq : ∃ᶠ z in 𝓝[≠] (0:ℝ), p.sum z = q.sum z := by
    refine (HH.frequently).filter_mono ?_
    apply nhdsWithin_mono
    intro z hz
    exact (show (0:ℝ) < z from hz).ne'
  have he := (hP.analyticAt.frequently_eq_iff_eventually_eq hQ.analyticAt).mp hFreq
  have E := hP.eq_formalMultilinearSeries_of_eventually hQ he
  funext n
  have e := congrArg (fun v : FormalMultilinearSeries ℝ ℝ ℝ => v.coeff n) E
  change p.coeff n=q.coeff n at e
  simp only [p,q,alternatingCoefficients,FormalMultilinearSeries.coeff_ofScalars] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) e

variable {Ω : Type*} [MeasurableSpace Ω]

private def shiftedSeries (C : Ω → ℕ → ℝ) (j : ℕ) (z : ℝ) (x : Ω) : ℝ :=
  ∑' k, (-z)^k*C x (j+k)

private theorem shiftedSeries_summable (C : Ω → ℕ → ℝ)
    (d B : ℝ) (hd : 0<d) (hB : 0≤B)
    (hC : ∀ x n, 0≤C x n ∧ C x n ≤ B/d^n)
    (x : Ω) (j : ℕ) (z : ℝ) (hz : |z|<d) :
    Summable (fun k => (-z)^k*C x (j+k)) := by
  have h : Summable (fun k : ℕ => (B/d^j)*(|z|/d)^k) :=
    (summable_geometric_of_lt_one (div_nonneg (abs_nonneg _) hd.le)
      ((div_lt_one hd).2 hz)).mul_left _
  refine h.of_norm_bounded (fun n => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_of_nonneg (hC x _).1]
  calc
    _ ≤ |z|^n*(B/d^(j+n)) := mul_le_mul_of_nonneg_left (hC x _).2 (pow_nonneg (abs_nonneg _) _)
    _ = _ := by rw [pow_add,div_pow]; ring

private theorem shiftedSeries_continuousAt (C : Ω → ℕ → ℝ)
    (d B : ℝ) (hd : 0<d) (hB : 0≤B)
    (hC : ∀ x n, 0≤C x n ∧ C x n ≤ B/d^n)
    (x : Ω) (j : ℕ) :
    ContinuousAt (fun z => shiftedSeries C j z x) 0 := by
  let p := alternatingCoefficients (fun n => C x (j+n))
  have hr : 0 < d/2 := by positivity
  have hh : |d/2| < d := by rw [abs_of_pos hr]; linarith
  have hp : 0 < p.radius := alternating_radius _ _ hr (shiftedSeries_summable C d B hd hB hC x j _ hh)
  have H := (p.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt.continuousAt
  convert H using 1
  funext z
  unfold shiftedSeries FormalMultilinearSeries.sum
  simp only [p,alternatingCoefficients_apply]

omit [MeasurableSpace Ω] in
private theorem shiftedSeries_zero (C : Ω → ℕ → ℝ) (x : Ω) (j : ℕ) :
    shiftedSeries C j 0 x = C x j := by
  unfold shiftedSeries
  have H (k : ℕ) (hk : k ≠ 0) : (-(0:ℝ))^k*C x (j+k)=0 := by
    rw [neg_zero,zero_pow hk,zero_mul]
  rw [tsum_eq_single 0 (fun k hk => H k hk)]
  simp

private theorem shiftedSeries_succ (C : Ω → ℕ → ℝ)
    (d B : ℝ) (hd : 0<d) (hB : 0≤B)
    (hC : ∀ x n, 0≤C x n ∧ C x n ≤ B/d^n)
    (x : Ω) (j : ℕ) (z : ℝ) (hz : |z|<d) (hn : z≠0) :
    shiftedSeries C (j+1) z x = (shiftedSeries C j z x-C x j)/(-z) := by
  have H := (shiftedSeries_summable C d B hd hB hC x j z hz).tsum_eq_zero_add
  change shiftedSeries C j z x =
    (-z)^0*C x (j+0) + ∑' k, (-z)^(k+1)*C x (j+(k+1)) at H
  have h (k : ℕ) : (-z)^(k+1)*C x (j+(k+1)) = (-z)*((-z)^k*C x (j+1+k)) := by
    rw [show j+(k+1)=j+1+k by omega,pow_succ]
    ring
  simp_rw [h,tsum_mul_left,pow_zero,one_mul,add_zero] at H
  rw [H]
  change _ = (C x j + (-z)*shiftedSeries C (j+1) z x-C x j)/(-z)
  field_simp [hn]
  <;> ring

/-- Positive scalar load samples suffice to make the exact pointwise
coefficient fields measurable. Individual diagonalizing vectors are
never selected jointly. -/
theorem positive_series_coefficients_measurable (C : Ω → ℕ → ℝ) (f : ℝ → Ω → ℝ)
    (d B r : ℝ) (hd : 0<d) (hB : 0≤B) (hr : 0<r)
    (hC : ∀ x n, 0≤C x n ∧ C x n ≤ B/d^n)
    (hMeas : ∀ z ∈ Ioo 0 r, Measurable (f z))
    (hSeries : ∀ z ∈ Ioo 0 r, ∀ x, HasSum (fun n => (-z)^n*C x n) (f z x)) :
    ∀ n, Measurable (fun x => C x n) := by
  let R := min r d / 2
  have hR : 0<R := half_pos (lt_min hr hd)
  have hRr : R<r := by unfold R; linarith [min_le_left r d]
  have hRd : R<d := by unfold R; linarith [min_le_right r d]
  let z := fun k : ℕ => (R/2)*(1/((k:ℝ)+1))
  have hZ (k : ℕ) : z k ∈ Ioo (0:ℝ) R := by
    constructor
    · unfold z; positivity
    · have H : (1:ℝ)/((k:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) k])
      unfold z
      exact (mul_le_of_le_one_right (by positivity) H).trans_lt (by linarith)
  have hZlim : Tendsto z atTop (𝓝 0) := by
    simpa only [z,mul_zero] using (tendsto_const_nhds (x:=R/2)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0))
  have hM (j : ℕ) : (∀ q ∈ Ioo (0:ℝ) R, Measurable (shiftedSeries C j q)) ∧
      Measurable (fun x => C x j) := by
    induction j with
    | zero =>
      have h₀ (q : ℝ) (hq : q ∈ Ioo (0:ℝ) R) : Measurable (shiftedSeries C 0 q) := by
        convert hMeas q ⟨hq.1,hq.2.trans hRr⟩ using 1
        funext x
        unfold shiftedSeries
        simpa only [zero_add] using (hSeries q ⟨hq.1,hq.2.trans hRr⟩ x).tsum_eq
      refine ⟨h₀,measurable_of_tendsto_metrizable (fun k => h₀ _ (hZ k)) ?_⟩
      rw [tendsto_pi_nhds]
      intro x
      simpa only [Function.comp_def,shiftedSeries_zero] using
        (shiftedSeries_continuousAt C d B hd hB hC x 0).tendsto.comp hZlim
    | succ j ih =>
      have h₀ (q : ℝ) (hq : q ∈ Ioo (0:ℝ) R) : Measurable (shiftedSeries C (j+1) q) := by
        have H := ((ih.1 q hq).sub ih.2).div_const (-q)
        convert H using 1
        funext x
        exact shiftedSeries_succ C d B hd hB hC x j q
          (by rw [abs_of_pos hq.1]; exact hq.2.trans hRd) hq.1.ne'
      refine ⟨h₀,measurable_of_tendsto_metrizable (fun k => h₀ _ (hZ k)) ?_⟩
      rw [tendsto_pi_nhds]
      intro x
      simpa only [Function.comp_def,shiftedSeries_zero] using
        (shiftedSeries_continuousAt C d B hd hB hC x (j+1)).tendsto.comp hZlim
  exact fun n => (hM n).2

theorem integrate_uniform_positive_series (μ : Measure Ω) [IsFiniteMeasure μ]
    (C : Ω → ℕ → ℝ) (f : ℝ → Ω → ℝ) (d B z : ℝ)
    (hd : 0<d) (_hB : 0≤B) (hz : |z|<d)
    (hM : ∀ n, Measurable (fun x => C x n))
    (hC : ∀ᵐ x ∂μ, ∀ n, 0≤C x n ∧ C x n ≤ B/d^n)
    (hSeries : ∀ᵐ x ∂μ, HasSum (fun n => (-z)^n*C x n) (f z x)) :
    HasSum (fun n => (-z)^n*(∫ x, C x n ∂μ)) (∫ x, f z x ∂μ) := by
  let b := fun n : ℕ => B*(|z|/d)^n
  have hS : Summable b := (summable_geometric_of_lt_one (div_nonneg (abs_nonneg _) hd.le)
    ((div_lt_one hd).2 hz)).mul_left _
  have hR := hasSum_integral_of_dominated_convergence (fun n (_ : Ω) => b n)
    (fun n => ((hM n).const_mul ((-z)^n)).aestronglyMeasurable)
    (fun n => hC.mono (fun x hx => by
      rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_of_nonneg (hx n).1]
      calc
        _ ≤ |z|^n*(B/d^n) := mul_le_mul_of_nonneg_left (hx n).2 (pow_nonneg (abs_nonneg _) _)
        _ = b n := by unfold b; rw [div_pow]; ring))
    (Eventually.of_forall (fun _ => hS)) (integrable_const (∑' n, b n)) hSeries
  simpa only [integral_const_mul] using hR

#print axioms positive_series_coefficients_unique
#print axioms positive_series_coefficients_measurable
#print axioms integrate_uniform_positive_series
end SAQG.Full.Dynamics
