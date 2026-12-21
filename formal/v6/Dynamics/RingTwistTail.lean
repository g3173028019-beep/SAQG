import Dynamics.RingWindingAsymptotic
import Mathlib.Analysis.PSeries

/-! The normalized higher-winding tail tends to zero, with the square
of the inverse winding as a fixed summable majorant. -/
noncomputable section
open Filter Topology
namespace SAQG.Full.Dynamics

theorem ring_twist_first_nonzero_dominates
    (w₀ : ℕ) (hw₀ : 0 < w₀) (c : ℕ → ℝ)
    (hc : ∀ w, |c w| ≤ 1) (hc₀ : c w₀ ≠ 0)
    (I : ℕ → ℕ → ℝ)
    (hp : ∀ k, 0 < I k w₀)
    (hb : ∀ k n,
      0 ≤ I k (w₀+n+1)/I k w₀ ∧
      I k (w₀+n+1)/I k w₀ ≤ ((w₀:ℝ)/((w₀+n+1:ℕ):ℝ))^(2*(k+1))) :
    ∀ᶠ k in atTop,
      I k w₀ * (c w₀ + ∑' n, c (w₀+n+1)*(I k (w₀+n+1)/I k w₀)) ≠ 0 := by
  let q : ℕ → ℝ := fun n => ((w₀:ℝ)/((w₀+n+1:ℕ):ℝ))^2
  have hq (n : ℕ) : 0 ≤ q n ∧ q n < 1 := by
    unfold q
    constructor
    · positivity
    · have H : (w₀:ℝ)/((w₀+n+1:ℕ):ℝ) < 1 := by
        apply (div_lt_one (by positivity)).mpr
        exact_mod_cast (show w₀ < w₀+n+1 by omega)
      exact (pow_lt_one₀ (by positivity) H (by decide : (2:ℕ) ≠ 0))
  have hs : Summable q := by
    have H : Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    have H₀ := ((summable_nat_add_iff (w₀+1)).mpr H).mul_left ((w₀:ℝ)^2)
    convert H₀ using 1
    funext n
    unfold q
    rw [show w₀+n+1 = n+(w₀+1) by omega]
    rw [div_pow,div_eq_mul_inv]
  apply winding_nonzero_coefficient (c w₀) hc₀ (fun k => I k w₀) _ hp
  apply winding_normalized_tail_limit (fun n => c (w₀+n+1)) q q
    (fun n => hc _) hq hs (fun n => (hq n).1)
  intro k n
  refine ⟨(hb k n).1,(hb k n).2.trans_eq ?_⟩
  unfold q
  rw [pow_mul, pow_succ', mul_comm]

#print axioms ring_twist_first_nonzero_dominates
end SAQG.Full.Dynamics
