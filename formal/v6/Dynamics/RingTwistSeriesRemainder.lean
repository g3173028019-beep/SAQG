import Dynamics.RingWindingIntegratedRemainder
import Dynamics.RingAsymptoticUniqueness
import Dynamics.RingTwistTail
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic

/-! Combine the per-image finite expansions without exchanging an
infinite power series, and exclude matching on an unbounded sequence
from a nonzero exact normalized moment. -/
noncomputable section
open Filter Topology
set_option maxHeartbeats 1500000
namespace SAQG.Full.Dynamics

theorem ring_twist_finite_series_remainder (c F B : ℕ → ℝ) (A : ℕ → ℕ → ℝ)
    (r : ℝ) (hr : 0 ≤ r) (N : ℕ)
    (hc : ∀ w, |c w| ≤ 1) (hb : Summable B)
    (hF : Summable (fun w => c w*F w))
    (hA : ∀ k, k<N → Summable (fun w => c w*A k w))
    (h : ∀ w, |F w-∑ k ∈ Finset.range N, (-1:ℝ)^k*r^(k+1)*A k w|
      ≤ r^(N+1)*B w) :
    |(∑' w, c w*F w) -
      (∑ k ∈ Finset.range N, (-1:ℝ)^k*r^(k+1)*(∑' w,c w*A k w))|
    ≤ r^(N+1)*(∑' w, B w) := by
  let G := fun k w => ((-1:ℝ)^k*r^(k+1))*(c w*A k w)
  let E := fun w => c w*F w-∑ k ∈ Finset.range N,G k w
  have hg (k : ℕ) (hk : k ∈ Finset.range N) : Summable (G k) :=
    (hA k (Finset.mem_range.mp hk)).mul_left _
  have he (w : ℕ) : E w = c w*(F w-∑ k ∈ Finset.range N, (-1:ℝ)^k*r^(k+1)*A k w) := by
    unfold E G
    rw [mul_sub,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have heB (w : ℕ) : ‖E w‖ ≤ r^(N+1)*B w := by
    rw [he,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc w)).trans (h w)
  have HS_aux (s : Finset ℕ) (hs : ∀ k ∈ s, Summable (G k)) :
      Summable (fun w => ∑ k ∈ s,G k w) := by
    induction s using Finset.induction_on with
    | empty => simpa using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
    | @insert k s hk IH =>
      simp_rw [Finset.sum_insert hk]
      exact (hs k (Finset.mem_insert_self _ _)).add
        (IH fun j hj => hs j (Finset.mem_insert_of_mem hj))
  have HS : Summable (fun w => ∑ k ∈ Finset.range N,G k w) := HS_aux _ hg
  have HE : Summable (fun w => ‖E w‖) :=
    (hb.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) heB
  have H := norm_tsum_le_tsum_norm HE
  have H' := HE.tsum_le_tsum heB (hb.mul_left _)
  rw [tsum_mul_left] at H'
  have E_s : (∑' w, E w) = (∑' w,c w*F w) -
      (∑ k ∈ Finset.range N,(-1:ℝ)^k*r^(k+1)*(∑' w,c w*A k w)) := by
    unfold E
    rw [hF.tsum_sub HS,Summable.tsum_finsetSum hg]
    simp_rw [G,tsum_mul_left]
  rw [E_s,Real.norm_eq_abs] at H
  exact H.trans H'

theorem ring_twisted_cannot_match_unbounded_of_exact_expansion
    (c : ℕ → ℝ) (T : ℕ → ℝ) (A : ℕ → ℕ → ℝ)
    (w₀ : ℕ) (B : ℕ → ℝ) (r : ℕ → ℝ)
    (hc : ∀ w, |c w| ≤ 1) (hw₀ : 0 < w₀) (hc₀ : c w₀ ≠ 0)
    (hpos : ∀ k, 0 < A k w₀)
    (hlo : ∀ k w, w < w₀ → c w*A k w = 0)
    (ha : ∀ k, Summable (fun w => c w*A k w))
    (hcmp : ∀ k n, 0 ≤ A k (w₀+n+1)/A k w₀ ∧
      A k (w₀+n+1)/A k w₀ ≤ ((w₀:ℝ)/((w₀+n+1:ℕ):ℝ))^(2*(k+1)))
    (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ h, 0 < r h)
    (hT : ∀ N h, |T h-∑ k ∈ Finset.range N, (-1:ℝ)^k*(∑' w,c w*A k w)*r h^(k+1)|
      ≤ B N*r h^(N+1)) (hz : ∀ h, T h=0) : False := by
  have hAll := winding_all_coefficients_zero_of_unbounded_match
    (fun k => (-1:ℝ)^k*(∑' w,c w*A k w)) B T r hr hp hz hT
  have hZ (k : ℕ) : (∑' w,c w*A k w) = 0 :=
    (mul_eq_zero.mp (hAll k)).resolve_left (pow_ne_zero _ (by norm_num))
  have H := ring_twist_first_nonzero_dominates w₀ hw₀ c hc hc₀ A hpos hcmp
  obtain ⟨k,hk⟩ := H.exists
  apply hk
  let D := fun w => c w*A k w
  have hsum := ha k
  have hhead : (∑ w ∈ Finset.range (w₀+1), D w) = D w₀ := by
    rw [Finset.sum_range_succ]
    have e : ∑ w ∈ Finset.range w₀,D w = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      exact hlo k w (Finset.mem_range.mp hw)
    rw [e,zero_add]
  have Hs := hsum.sum_add_tsum_nat_add (w₀+1)
  rw [hhead] at Hs
  have he : (∑' n : ℕ, D (n+(w₀+1))) =
      A k w₀*(∑' n, c (w₀+n+1)*(A k (w₀+n+1)/A k w₀)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold D
    rw [show n+(w₀+1)=w₀+n+1 by omega]
    field_simp [(hpos k).ne']
  rw [he,show (∑' w,D w)=0 from hZ k] at Hs
  unfold D at Hs
  linarith only [Hs, show A k w₀*(c w₀+∑' n,c (w₀+n+1)*(A k (w₀+n+1)/A k w₀)) =
    c w₀*A k w₀ + A k w₀*(∑' n,c (w₀+n+1)*(A k (w₀+n+1)/A k w₀)) by ring]

#print axioms ring_twist_finite_series_remainder
#print axioms ring_twisted_cannot_match_unbounded_of_exact_expansion
end SAQG.Full.Dynamics
