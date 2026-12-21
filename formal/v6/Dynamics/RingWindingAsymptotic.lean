import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! The finite geometric expansion of the actual winding filter and the
separate noncancellation argument. The inverse-frequency series is never
assumed convergent. -/
noncomputable section
open Filter Topology
namespace SAQG.Full.Dynamics

theorem winding_filter_finite_expansion (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    x/(1+x) = (∑ k ∈ Finset.range N, (-1:ℝ)^k * x^(k+1))
      + (-1:ℝ)^N * x^(N+1)/(1+x) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ (-1:ℝ), pow_succ x (N+1)]
      have h : (1+x) ≠ 0 := by positivity
      field_simp [h]
      ring

theorem winding_filter_remainder (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    |x/(1+x) - (∑ k ∈ Finset.range N, (-1:ℝ)^k * x^(k+1))| ≤ x^(N+1) := by
  have h := winding_filter_finite_expansion x hx N
  have H : x/(1+x) - (∑ k ∈ Finset.range N, (-1:ℝ)^k * x^(k+1)) =
      (-1:ℝ)^N * x^(N+1)/(1+x) := by linarith only [h]
  rw [H, abs_div, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg hx _),
    abs_of_pos (by positivity : 0 < 1+x)]
  exact div_le_self (pow_nonneg hx _) (by linarith)

theorem winding_normalized_tail_limit (a q g : ℕ → ℝ)
    (ha : ∀ w, |a w| ≤ 1) (hq : ∀ w, 0 ≤ q w ∧ q w < 1)
    (hg : Summable g) (hgn : ∀ w, 0 ≤ g w)
    (r : ℕ → ℕ → ℝ)
    (hr : ∀ k w, 0 ≤ r k w ∧ r k w ≤ g w * q w ^ k) :
    Tendsto (fun k => ∑' w, a w * r k w) atTop (𝓝 0) := by
  have hb (k w : ℕ) : ‖a w * r k w‖ ≤ g w * q w ^ k := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr k w).1]
    exact (mul_le_of_le_one_left (hr k w).1 (ha w)).trans (hr k w).2
  have hc (w : ℕ) : Tendsto (fun k => a w * r k w) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun k => hb k w)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hq w).1 (hq w).2).const_mul (g w)
  have H := tendsto_tsum_of_dominated_convergence hg hc
    (Filter.Eventually.of_forall (fun k w =>
      (hb k w).trans (mul_le_of_le_one_right (hgn w)
        (pow_le_one₀ (hq w).1 (hq w).2.le))))
  simpa using H

theorem winding_nonzero_coefficient (a₀ : ℝ) (ha₀ : a₀ ≠ 0)
    (lead tail : ℕ → ℝ) (hl : ∀ k, 0 < lead k)
    (h : Tendsto tail atTop (𝓝 0)) :
    ∀ᶠ k in atTop, lead k * (a₀ + tail k) ≠ 0 := by
  have H : Tendsto (fun k => a₀ + tail k) atTop (𝓝 a₀) := by
    simpa using h.const_add a₀
  filter_upwards [H.eventually_ne ha₀] with k hk
  exact mul_ne_zero (hl k).ne' hk

#print axioms winding_filter_finite_expansion
#print axioms winding_filter_remainder
#print axioms winding_normalized_tail_limit
#print axioms winding_nonzero_coefficient
end SAQG.Full.Dynamics
