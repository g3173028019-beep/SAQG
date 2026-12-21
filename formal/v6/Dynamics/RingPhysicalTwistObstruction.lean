import Dynamics.RingPhysicalTwistSummable
import Dynamics.RingPhysicalTwistRemainder
import Dynamics.RingTwistSeriesRemainder

/-! No finite twist preparation can cancel the original resolved positive
winding correction along a sequence of divergent harmonics. The moment
normalization and remainders refer to one and the same measured law. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SAQG.Full.Dynamics

def ringResolvedPositiveMoment (ν : Measure ResolvedPair) (l : ℝ) (k w : ℕ) : ℝ :=
  if w = 0 then 0 else ∫ q,ringResolvedMoment l w (k+1) q ∂(ringTime.prod ν)

def ringResolvedPositiveImage (ν : Measure ResolvedPair) (l r : ℝ) (w : ℕ) : ℝ :=
  if w = 0 then 0 else ∫ q,ringResolvedTwistResponse l w r q ∂(ringTime.prod ν)

set_option maxHeartbeats 2000000 in
theorem ring_resolved_twists_no_unbounded_match (ν : Measure ResolvedPair) [IsFiniteMeasure ν]
    (l δ C : ℝ) (hδ : 0 < δ) (hl : 0 < l) (c : ℕ → ℝ) (hc : ∀ w, |c w| ≤ 1)
    (w₀ : ℕ) (hw₀ : 0 < w₀) (hc₀ : c w₀ ≠ 0)
    (hlo : ∀ w, 0 < w → w < w₀ → c w = 0)
    (hν : ∀ᵐ q ∂ν, (q.2 ∈ Icc (0:ℝ) 1 ∧ δ ≤ q.1.1 ∧ δ ≤ q.1.2 ∧
      |q.1.2-q.1.1| ≤ C))
    (hne : ν {q : ResolvedPair | q.1.1 ≠ q.1.2} ≠ 0)
    (h : ℕ → ℕ) (hpos : ∀ j, 0 < h j) (hLim : Tendsto h atTop atTop) :
    ¬ ∀ j, (∑' w, c w*ringResolvedPositiveImage ν l (((h j:ℕ):ℝ)^2)⁻¹ w) = 0 := by
  intro hz
  let r := fun j => (((h j:ℕ):ℝ)^2)⁻¹
  let A := ringResolvedPositiveMoment ν l
  let F := fun j => ringResolvedPositiveImage ν l (r j)
  let T := fun j => ∑' w,c w*F j w
  let B := fun N => ∑' w,A N w
  have hr : ∀ j, 0 < r j := fun j => inv_pos.mpr (pow_pos (by exact_mod_cast hpos j) _)
  have hR : Tendsto r atTop (𝓝 0) := by
    have H := (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hLim
    simpa only [r,Function.comp_apply,inv_pow,zero_pow (by decide : (2:ℕ) ≠ 0)] using H.pow 2
  have hAs (k : ℕ) (c' : ℕ → ℝ) (hc' : ∀ w, |c' w| ≤ 1) :
      Summable (fun w => c' w*A k w) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [A,ringResolvedPositiveMoment,Nat.succ_ne_zero,if_false] using
      ring_resolved_actual_moments_summable ν l δ C hδ hl (k+1) c' hc' hν
  have hB (k : ℕ) : Summable (A k) := by
    simpa using hAs k (fun _ => 1) (by simp)
  have hpA (k w : ℕ) : 0 ≤ A k w := by
    by_cases hw : w=0
    · simp [A,ringResolvedPositiveMoment,hw]
    · simpa [A,ringResolvedPositiveMoment,hw] using
        (ring_resolved_moment_positive ν l δ C hδ hl w (k+1) (Nat.pos_of_ne_zero hw) hν hne).le
  have hRem (N j w : ℕ) :
      |F j w-∑ k ∈ Finset.range N,(-1:ℝ)^k*r j^(k+1)*A k w| ≤ r j^(N+1)*A N w := by
    by_cases hw : w=0
    · simp [F,A,ringResolvedPositiveImage,ringResolvedPositiveMoment,hw]
    · simpa [F,A,ringResolvedPositiveImage,ringResolvedPositiveMoment,hw] using
        ring_resolved_actual_twist_finite_expansion ν l δ C hδ hl w N (Nat.pos_of_ne_zero hw)
          (r j) (hr j).le hν
  have hFs (j : ℕ) : Summable (fun w => c w*F j w) := by
    refine (((hB 0).mul_left (r j)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => ?_)).of_norm
    have H := hRem 0 j w
    simp only [Finset.range_zero,Finset.sum_empty,sub_zero,zero_add,pow_one] at H
    rw [norm_mul,Real.norm_eq_abs (c w),Real.norm_eq_abs (F j w)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc w)).trans H
  have hFull (N j : ℕ) :
      |T j-∑ k ∈ Finset.range N, (-1:ℝ)^k*(∑' w,c w*A k w)*r j^(k+1)| ≤ B N*r j^(N+1) := by
    have H := ring_twist_finite_series_remainder c (F j) (A N) A (r j) (hr j).le N
      hc (hB N) (hFs j) (fun k _ => hAs k c hc) (hRem N j)
    have hsum : (∑ k ∈ Finset.range N, (-1:ℝ)^k*(∑' w,c w*A k w)*r j^(k+1)) =
        (∑ k ∈ Finset.range N, (-1:ℝ)^k*r j^(k+1)*(∑' w,c w*A k w)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsum,mul_comm (B N)]
    exact H
  have hp₀ (k : ℕ) : 0 < A k w₀ := by
    simpa [A,ringResolvedPositiveMoment,hw₀.ne'] using
      ring_resolved_moment_positive ν l δ C hδ hl w₀ (k+1) hw₀ hν hne
  have hRatio (k n : ℕ) :
      0 ≤ A k (w₀+n+1)/A k w₀ ∧
      A k (w₀+n+1)/A k w₀ ≤ ((w₀:ℝ)/((w₀+n+1:ℕ):ℝ))^(2*(k+1)) := by
    refine ⟨div_nonneg (hpA _ _) (hp₀ k).le, (div_le_iff₀ (hp₀ k)).2 ?_⟩
    have hw : 0 < w₀+n+1 := Nat.succ_pos _
    simpa [A,ringResolvedPositiveMoment,hw.ne',hw₀.ne'] using
      ring_resolved_moment_order ν l δ C hδ hl w₀ (w₀+n+1) (k+1) hw₀ (by omega) hν
  apply ring_twisted_cannot_match_unbounded_of_exact_expansion c T A w₀ B r hc hw₀ hc₀
    hp₀ ?_ (fun k => hAs k c hc) hRatio hR hr hFull hz
  intro k w hw
  by_cases he : w=0
  · simp [A,ringResolvedPositiveMoment,he]
  · rw [hlo w (Nat.pos_of_ne_zero he) hw,zero_mul]

#print axioms ring_resolved_twists_no_unbounded_match
end SAQG.Full.Dynamics
