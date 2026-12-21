import Dynamics.CompliancePhysicalMoments

/-! Exact finite-order spacelike expansion in §20. The coefficients are
positive inverse moments of the actual translated compliance prescription.
This result is at finite order with a proved remainder, not a guessed
analytic continuation of the full quantum metric. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace SAQG.Full.Dynamics.ComplianceCone

theorem inverse_shift_finite_series (s t : ℝ) (hs : 0<s) (ht : 0≤t) (N : ℕ) :
    (s+t)⁻¹ = (∑ k ∈ Finset.range N, (-t)^k/s^(k+1)) +
      (-t)^N/(s^N*(s+t)) := by
  have hp : s+t ≠ 0 := (by positivity : 0<s+t).ne'
  induction N with
  | zero => simp [one_div]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have E : (-t)^n/(s^n*(s+t)) =
        (-t)^n/s^(n+1) + (-t)^(n+1)/(s^(n+1)*(s+t)) := by
      rw [pow_succ s n, pow_succ (-t) n]
      field_simp [hs.ne', hp, pow_ne_zero _ hs.ne']
      <;> ring
    rw [E]
    ring

private theorem moment_series_remainder_bound (s d w z : ℝ) (N : ℕ)
    (hd : 0<d) (hs : d≤s) (hw : 0≤w) (hW : w≤1) (hz : 0≤z) :
    |(-z*w)^N/(s^N*(s+z*w))| ≤ z^N/d^(N+1) := by
  have hs₀ := hd.trans_le hs
  have hq : 0≤z*w := mul_nonneg hz hw
  have hsq : 0<s+z*w := by positivity
  have hu : 0≤(z*w)^N := pow_nonneg hq _
  have hNum : (z*w)^N ≤ z^N := pow_le_pow_left₀ hq
    (by simpa using mul_le_mul_of_nonneg_left hW hz) _
  have hde : 0 < d^(N+1) := pow_pos hd _
  have hDe : d^(N+1) ≤ s^N*(s+z*w) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hd.le hs _) (by linarith) hd.le (pow_nonneg hs₀.le _)
  rw [abs_div,abs_pow,abs_of_pos (mul_pos (pow_pos hs₀ _) hsq)]
  have hneg : -z*w = -(z*w) := by ring
  rw [hneg,abs_neg,abs_of_nonneg hq]
  exact (div_le_div_of_nonneg_right hNum (by positivity)).trans
    (div_le_div_of_nonneg_left (pow_nonneg hz _) hde hDe)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def trueCoefficient (S w : Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ q, (w q)^n / (S q)^(n+1) ∂μ

theorem measured_shift_Taylor
    (S w : Ω → ℝ) (hS : Measurable S) (hw : Measurable w)
    (d z : ℝ) (hd : 0 < d) (hz : 0 ≤ z)
    (hgap : ∀ᵐ q ∂μ, d ≤ S q) (hweight : ∀ᵐ q ∂μ, 0 ≤ w q ∧ w q ≤ 1)
    (N : ℕ) :
    |(∫ q, (S q+z*w q)⁻¹ ∂μ) -
      ∑ k ∈ Finset.range N, (-z)^k*trueCoefficient μ S w k| ≤
      (z^N/d^(N+1))*μ.real univ := by
  let a := fun (k : ℕ) q => (-z)^k*((w q)^k/(S q)^(k+1))
  let r := fun q => (-z*w q)^N/((S q)^N*(S q+z*w q))
  have ha (k : ℕ) : Integrable (a k) μ := by
    refine (integrable_const (z^k/d^(k+1))).mono'
      (show Measurable (a k) by unfold a; fun_prop).aestronglyMeasurable ?_
    filter_upwards [hgap,hweight] with q hq hwq
    have hpos : 0 < S q := hd.trans_le hq
    have hnum : (w q)^k ≤ 1 := by simpa using pow_le_pow_left₀ hwq.1 hwq.2 k
    unfold a
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_of_nonneg hz,abs_of_nonneg (div_nonneg (pow_nonneg hwq.1 _) (pow_nonneg hpos.le _))]
    calc
      _ ≤ z^k*(1/(S q)^(k+1)) := by
        gcongr
      _ = z^k/(S q)^(k+1) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hd _)
        (pow_le_pow_left₀ hd.le hq _)
  have hr : Integrable r μ := by
    refine (integrable_const (z^N/d^(N+1))).mono'
      (show Measurable r by unfold r; fun_prop).aestronglyMeasurable ?_
    filter_upwards [hgap,hweight] with q hq hwq
    rw [Real.norm_eq_abs]
    exact moment_series_remainder_bound _ _ _ _ _ hd hq hwq.1 hwq.2 hz
  have hEq : (fun q => (S q+z*w q)⁻¹) =ᵐ[μ] fun q => (∑ k ∈ Finset.range N, a k q) + r q := by
    filter_upwards [hgap,hweight] with q hq hwq
    unfold a r
    rw [inverse_shift_finite_series _ _ (hd.trans_le hq) (mul_nonneg hz hwq.1) N]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [show -(z*w q) = (-z)*(w q) by ring, mul_pow]
      ring
    · rw [neg_mul]
  have hSum : Integrable (fun q => ∑ k ∈ Finset.range N, a k q) μ :=
    integrable_finsetSum _ (fun k _ => ha k)
  have H := integral_congr_ae hEq
  rw [integral_add hSum hr, integral_finsetSum _ (fun k _ => ha k)] at H
  simp only [a,integral_const_mul] at H
  unfold trueCoefficient
  rw [H,add_sub_cancel_left]
  have E := norm_integral_le_integral_norm (μ:=μ) r
  rw [Real.norm_eq_abs] at E
  have Hle := integral_mono_ae hr.norm (integrable_const (z^N/d^(N+1))) (by
    filter_upwards [hgap,hweight] with q hq hwq
    rw [Real.norm_eq_abs]
    exact moment_series_remainder_bound _ _ _ _ _ hd hq hwq.1 hwq.2 hz)
  rw [integral_const,smul_eq_mul,mul_comm] at Hle
  exact E.trans Hle

#print axioms measured_shift_Taylor
end SAQG.Full.Dynamics.ComplianceCone
