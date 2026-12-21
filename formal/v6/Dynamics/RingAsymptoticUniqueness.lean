import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! A sequence of equal residues at unbounded positive harmonics
annihilates every finite asymptotic coefficient. -/
noncomputable section
open Filter Topology
namespace SAQG.Full.Dynamics

theorem winding_all_coefficients_zero_of_unbounded_match
    (A C f : ℕ → ℝ) (t : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ j, 0 < t j)
    (hz : ∀ j, f j = 0)
    (h : ∀ N j, |f j - ∑ k ∈ Finset.range N, A k * (t j)^(k+1)|
      ≤ C N * (t j)^(N+1)) :
    ∀ k, A k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      have hB (j : ℕ) : |A k| ≤ C (k+1) * t j := by
        have H := h (k+1) j
        have H₀ : (∑ r ∈ Finset.range k, A r * (t j)^(r+1)) = 0 := by
          apply Finset.sum_eq_zero
          intro r hr
          rw [ih r (Finset.mem_range.mp hr), zero_mul]
        rw [hz,Finset.sum_range_succ,H₀,zero_add,zero_sub,abs_neg,abs_mul,
          abs_of_nonneg (pow_nonneg (hp j).le _),pow_succ (t j) (k+1)] at H
        apply le_of_mul_le_mul_right (a := (t j)^(k+1)) _ (pow_pos (hp j) _)
        calc
          _ ≤ _ := H
          _ = _ := by ring
      have H : Tendsto (fun j => C (k+1)*t j) atTop (𝓝 0) := by
        simpa using ht.const_mul (C (k+1))
      exact abs_eq_zero.mp (le_antisymm
        (ge_of_tendsto H (Eventually.of_forall hB)) (abs_nonneg _))

#print axioms winding_all_coefficients_zero_of_unbounded_match
end SAQG.Full.Dynamics
