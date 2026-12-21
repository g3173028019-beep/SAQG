import Dynamics.RingWindingAsymptotic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! A finite expansion integrated against the actual winding weight.
The signed remainder is controlled by the first omitted absolute
moment, with no infinite full-series hypothesis. -/
noncomputable section
open MeasureTheory
namespace SAQG.Full.Dynamics

theorem ring_filter_moment_remainder {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (a c : X → ℝ) (r : ℝ) (hr : 0 ≤ r) (N : ℕ)
    (ha : Measurable a) (hc : Measurable c) (ha₀ : ∀ᵐ x ∂μ, 0 ≤ a x)
    (hI : ∀ k ≤ N, Integrable (fun x => c x * (a x)^(k+1)) μ) :
    |(∫ x, c x * ((r*a x)/(1+r*a x)) ∂μ) -
      (∑ k ∈ Finset.range N, (-1:ℝ)^k * r^(k+1) *
        (∫ x, c x*(a x)^(k+1) ∂μ))|
    ≤ r^(N+1)*(∫ x, ‖c x*(a x)^(N+1)‖ ∂μ) := by
  let F := fun x => c x * ((r*a x)/(1+r*a x))
  let H := fun (k : ℕ) x => ((-1:ℝ)^k * r^(k+1))*(c x*(a x)^(k+1))
  let R := fun x => F x - ∑ k ∈ Finset.range N, H k x
  let p := fun x => r^(N+1)*‖c x*(a x)^(N+1)‖
  have hp : Integrable p μ := (hI N le_rfl).norm.const_mul _
  have hR : ∀ᵐ x ∂μ, ‖R x‖ ≤ p x := by
    filter_upwards [ha₀] with x hx
    have he : R x = c x * ((r*a x)/(1+r*a x) -
        (∑ k ∈ Finset.range N, (-1:ℝ)^k * (r*a x)^(k+1))) := by
      unfold R F H
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]
      ring
    rw [he,norm_mul,Real.norm_eq_abs ((r*a x)/(1+r*a x) -
      (∑ k ∈ Finset.range N, (-1:ℝ)^k * (r*a x)^(k+1)))]
    have H := mul_le_mul_of_nonneg_left
      (winding_filter_remainder (r*a x) (mul_nonneg hr hx) N) (norm_nonneg (c x))
    refine H.trans_eq ?_
    unfold p
    rw [mul_pow,norm_mul,Real.norm_of_nonneg (pow_nonneg hx _)]
    ring
  have hMR : Measurable R := by
    unfold R F H
    fun_prop
  have hRi : Integrable R μ := hp.mono' hMR.aestronglyMeasurable hR
  have hHi : ∀ k ∈ Finset.range N, Integrable (H k) μ := fun k hk =>
    (hI k (Nat.le_of_lt (Finset.mem_range.mp hk))).const_mul _
  have hSi : Integrable (fun x => ∑ k ∈ Finset.range N,H k x) μ :=
    integrable_finsetSum _ hHi
  have hFi : Integrable F μ := by
    have he : (fun x => R x+∑ k ∈ Finset.range N,H k x) = F := by
      funext x
      unfold R
      ring
    exact he ▸ hRi.add hSi
  have hRint : (∫ x,R x ∂μ) = (∫ x,F x ∂μ) -
      ∑ k ∈ Finset.range N, (-1:ℝ)^k*r^(k+1)*(∫ x,c x*(a x)^(k+1) ∂μ) := by
    unfold R
    rw [integral_sub hFi hSi, integral_finsetSum _ hHi]
    simp_rw [H,integral_const_mul]
  change |(∫ x,F x ∂μ) -
      (∑ k ∈ Finset.range N, (-1:ℝ)^k * r^(k+1) *
        (∫ x,c x*(a x)^(k+1) ∂μ))| ≤ _
  rw [← hRint,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hRi.norm hp hR).trans_eq ?_)
  unfold p
  rw [integral_const_mul]

#print axioms ring_filter_moment_remainder
end SAQG.Full.Dynamics
