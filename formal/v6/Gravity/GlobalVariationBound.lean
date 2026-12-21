import Gravity.ContinuumReal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-! The actual sampled action has a uniform third derivative as soon as the
geometric third-order hinge estimates are uniform and the refined incidence
count is quartically controlled. Statements in this file do not construct the
uniform angular estimates. In particular neither independent C³ at each scale
nor a pointwise value estimate supplies those hypotheses. -/
open Set Filter Topology SAQG.Gravity
open scoped BigOperators

namespace SAQG.Sections.Gravity

private theorem third_product_bound (f g : ℝ → ℝ) (t A B : ℝ)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (bf : ∀ j ≤ (3:ℕ), |iteratedDeriv j f t| ≤ A)
    (bg : ∀ j ≤ (3:ℕ), |iteratedDeriv j g t| ≤ B) :
    |iteratedDeriv 3 (fun s => f s*g s) t| ≤ 8*(A*B) := by
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt]
  calc
    _ ≤ ∑ j ∈ Finset.range 4, |((3:ℕ).choose j : ℝ)*iteratedDeriv j f t*
      iteratedDeriv (3-j) g t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 4, (((3:ℕ).choose j : ℝ)*(A*B)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ 3 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((3:ℕ).choose j : ℝ)),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (bf j hj') (bg (3-j) (Nat.sub_le 3 j)) (abs_nonneg _) hA) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_num

private theorem third_tot_bound {X : Type} (xs : List X) (f : X → ℝ → ℝ) (t B : ℝ)
    (hs : ∀ x ∈ xs, ContDiff ℝ 3 (f x))
    (hb : ∀ x ∈ xs, |iteratedDeriv 3 (f x) t| ≤ B) :
    ContDiff ℝ 3 (fun u => tot xs (fun x => f x u)) ∧
      |iteratedDeriv 3 (fun u => tot xs (fun x => f x u)) t| ≤ (xs.length:ℝ)*B := by
  induction xs with
  | nil => simp [tot, contDiff_const]
  | cons x xs ih =>
    have H := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
      (fun y hy => hb y (List.mem_cons_of_mem x hy))
    have hsx := hs x List.mem_cons_self
    have hbx := hb x List.mem_cons_self
    simp only [tot]
    constructor
    · exact hsx.add H.1
    · rw [iteratedDeriv_fun_add hsx.contDiffAt H.1.contDiffAt]
      calc
        _ ≤ |iteratedDeriv 3 (f x) t| +
            |iteratedDeriv 3 (fun u => tot xs (fun y => f y u)) t| := abs_add_le _ _
        _ ≤ B+(xs.length:ℝ)*B := add_le_add hbx H.2
        _ = ((x::xs).length:ℝ)*B := by simp [add_mul, add_comm]

private theorem tot_smooth {X : Type} (xs : List X) (f : X → ℝ → ℝ)
    (hf : ∀ x ∈ xs, ContDiff ℝ 3 (f x)) :
    ContDiff ℝ 3 (fun t => tot xs (fun x => f x t)) := by
  induction xs with
  | nil => exact contDiff_const
  | cons x xs ih =>
    exact (hf x List.mem_cons_self).add (ih (fun y hy => hf y (List.mem_cons_of_mem x hy)))

private theorem tot_ones {X : Type} (xs : List X) :
    tot xs (fun _ => (1:ℝ)) = (xs.length:ℝ) := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih => simp [tot, ih, add_comm]

/-- The exact action uses these two factors, including the actual test and
registered charge, not a synthetic action independent of the source mesh. -/
def SampledHistory.chargeTest (R : SampledHistory (K:=ℝ)) (n : Nat) (h : R.H n)
    (t : ℝ) : ℝ := R.test n t h * (R.mesh n t).charge h

theorem sampled_uniform_third (R : SampledHistory (K:=ℝ)) (L : LocalChartEstimates R)
    (r A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (fixed : ∀ n t, (R.mesh n t).hinges = (R.mesh n 0).hinges)
    (sc : ∀ n h, ContDiff ℝ 3 (R.chargeTest n h))
    (sd : ∀ n h, ContDiff ℝ 3 (fun t => (R.wedges n t).defect h))
    (bc : ∀ n h t, |t| ≤ r → ∀ j ≤ (3:ℕ), |iteratedDeriv j (R.chargeTest n h) t| ≤
      A*(L.meshScale n)^2)
    (bd : ∀ n h t, |t| ≤ r → ∀ j ≤ (3:ℕ),
      |iteratedDeriv j (fun s => (R.wedges n s).defect h) t| ≤ B*(L.meshScale n)^2) :
    (∀ n, ContDiff ℝ 3 (R.action n)) ∧
      ∀ n t, |t| ≤ r → |iteratedDeriv 3 (R.action n) t| ≤ 8*(A*B)*L.countConst := by
  let f := fun (n : Nat) (h : R.H n) (s : ℝ) =>
    R.chargeTest n h s * (R.wedges n s).defect h
  have e (n : Nat) : R.action n = fun s => tot (R.mesh n 0).hinges (fun h => f n h s) := by
    funext t
    simp only [SampledHistory.action, fixed n t]
    apply tot_ext
    intro h
    simp only [f, SampledHistory.chargeTest, mul_assoc]
  have hs (n : Nat) (h : R.H n) : ContDiff ℝ 3 (f n h) := (sc n h).mul (sd n h)
  have H (n : Nat) (t : ℝ) (ht : |t| ≤ r) :
      |iteratedDeriv 3 (R.action n) t| ≤ 8*(A*B)*L.countConst := by
    let s := L.meshScale n
    have hb (h : R.H n) : |iteratedDeriv 3 (f n h) t| ≤ 8*(A*B)*s^4 := by
      convert third_product_bound _ _ t (A*s^2) (B*s^2) (sc n h) (sd n h)
        (by positivity) (by positivity) (bc n h t ht) (bd n h t ht) using 1; ring
    have K := (third_tot_bound (R.mesh n 0).hinges (f n) t (8*(A*B)*s^4)
      (fun h _ => hs n h) (fun h _ => hb h)).2
    have cnt := L.count n 0
    rw [tot_ones] at cnt
    rw [e]
    refine K.trans ?_
    calc
      _ = (8*(A*B))*(((R.mesh n 0).hinges.length:ℝ)*s^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left cnt (by positivity)
  refine ⟨?_, H⟩
  intro n
  rw [e]
  exact tot_smooth (R.mesh n 0).hinges (f n) (fun h _ => hs n h)

#print axioms sampled_uniform_third

end SAQG.Sections.Gravity
