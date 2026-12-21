import Dynamics.DoubleArmSqueezedParity
import Mathlib.Analysis.SpecificLimits.Normed

/-! Square summability with two powers of the number weight for the
explicit even and odd squeezed oscillator vectors. This is the
domain estimate needed for finite-coordinate truncations. -/
noncomputable section
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1150000

theorem squeezedParityVector_sq_le (η σ : ℝ) (hσ : σ=0 ∨ σ=1) (k : ℕ) :
    (squeezedParityVector η σ k)^2 ≤ (2*(k:ℝ)+1)*(η^2)^k := by
  have hσ₀ : 0 ≤ σ := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hσ₁ : σ ≤ 1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  induction k with
  | zero => norm_num [squeezedParityVector]
  | succ k IH =>
      have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
      have hd : 0 < 2*(k:ℝ)+2 := by positivity
      let D : ℝ := (2*(k:ℝ)+2*σ+1)/(2*(k:ℝ)+2)
      have hd₀ : 0 ≤ D := by unfold D; positivity
      have hD : D ≤ (2*(k:ℝ)+3)/(2*(k:ℝ)+2) := by
        unfold D
        exact div_le_div_of_nonneg_right (by linarith) hd.le
      have hFrac : D*(2*(k:ℝ)+1) ≤ 2*((k:ℝ)+1)+1 := by
        calc
          _ ≤ ((2*(k:ℝ)+3)/(2*(k:ℝ)+2))*(2*(k:ℝ)+1) :=
            mul_le_mul_of_nonneg_right hD (by positivity)
          _ ≤ (2*(k:ℝ)+3)/(2*(k:ℝ)+2)*(2*(k:ℝ)+2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by rw [div_mul_cancel₀ _ hd.ne']; ring
      rw [squeezedParityVector,pow_succ (η^2),mul_pow,neg_sq,mul_pow,Nat.cast_succ]
      change η^2*(oscillatorParityStep σ k)^2*(squeezedParityVector η σ k)^2 ≤ _
      rw [show (oscillatorParityStep σ k)^2=D from Real.sq_sqrt hd₀]
      calc
        _ ≤ η^2*D*((2*(k:ℝ)+1)*(η^2)^k) := mul_le_mul_of_nonneg_left IH (by positivity)
        _ = (η^2*(η^2)^k)*(D*(2*(k:ℝ)+1)) := by ring
        _ ≤ (η^2*(η^2)^k)*(2*((k:ℝ)+1)+1) :=
          mul_le_mul_of_nonneg_left hFrac (by positivity)
        _ = _ := by ring

private theorem squeezed_weighted_square_of_eta (η σ : ℝ)
    (hη₀ : 0 < η) (hη₁ : η < 1) (hσ : σ=0 ∨ σ=1) :
    Summable (fun k : ℕ => ((k:ℝ)+1)^2*(squeezedParityVector η σ k)^2) := by
  let r := η^2
  have hr₀ : 0 < r := by unfold r; positivity
  have hr₁ : r < 1 := by
    unfold r
    simpa using pow_lt_pow_left₀ hη₁ hη₀.le (by decide : (2:ℕ)≠0)
  have hG : Summable (fun k : ℕ => (k:ℝ)^3*r^k) :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3 (r:=r) (by rwa [Real.norm_of_nonneg hr₀.le])
  have hShift : Summable (fun k : ℕ => ((k:ℝ)+1)^3*r^(k+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 hG
  have hEnv : Summable (fun k : ℕ => 2*((k:ℝ)+1)^3*r^k) := by
    convert (hShift.mul_left (2/r)) using 1
    funext k
    rw [pow_succ]
    field_simp [hr₀.ne']
    <;> ring
  refine Summable.of_nonneg_of_le (g := fun k : ℕ => ((k:ℝ)+1)^2*(squeezedParityVector η σ k)^2)
    (f := fun k : ℕ => 2*((k:ℝ)+1)^3*r^k) (fun k=>by positivity) (fun k=>?_) hEnv
  have hP := squeezedParityVector_sq_le η σ hσ k
  calc
    _ ≤ ((k:ℝ)+1)^2*((2*(k:ℝ)+1)*r^k) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ ((k:ℝ)+1)^2*((2*((k:ℝ)+1))*r^k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr₀.le _)) (sq_nonneg _)
    _ = _ := by ring

theorem squeezed_parity_weighted_square_summable (α B σ : ℝ)
    (hα : 0 < α) (hB : 0 < B) (hσ : σ=0 ∨ σ=1) :
    let η := oscillatorEta α B
    Summable (fun k : ℕ => ((k:ℝ)+1)^2*(squeezedParityVector η σ k)^2) := by
  intro η
  have H := oscillatorEta_calibration α B hα hB
  exact squeezed_weighted_square_of_eta η σ H.1 H.2.1 hσ

theorem squeezed_parity_square_summable (α B σ : ℝ)
    (hα : 0 < α) (hB : 0 < B) (hσ : σ=0 ∨ σ=1) :
    let η := oscillatorEta α B
    Summable (fun k => (squeezedParityVector η σ k)^2) := by
  intro η
  refine Summable.of_nonneg_of_le
    (g:=fun k : ℕ=>(squeezedParityVector η σ k)^2) (f:=fun k : ℕ=>((k:ℝ)+1)^2*(squeezedParityVector η σ k)^2)
    (fun k => sq_nonneg _) (fun k=>?_)
    (squeezed_parity_weighted_square_summable α B σ hα hB hσ)
  have h : 1 ≤ ((k:ℝ)+1)^2 := by
    have hK : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    nlinarith only [hK,sq_nonneg (k:ℝ)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (sq_nonneg (squeezedParityVector η σ k))

#print axioms squeezedParityVector_sq_le
#print axioms squeezed_parity_weighted_square_summable
#print axioms squeezed_parity_square_summable
end SAQG.Full.Dynamics.DoubleArm
