import Dynamics.DoubleArmSpinCoordinates
import Mathlib.Algebra.Order.Chebyshev

/-! Real two-axis consequence of the Schwinger Casimir, derived in the
same physical magnetic basis. No commutation of S₁ with S₃ is used. -/
noncomputable section
open Matrix Set
namespace SAQG.Full.Dynamics.DoubleArm

private theorem hopping_square (N k : ℕ) : hopping N k^2 =
    (((k+1:ℕ):ℝ)*((N-k:ℕ):ℝ))/4 := by
  unfold hopping
  rw [div_pow,Real.sq_sqrt (by positivity)]
  norm_num

private theorem spinOne_nonadjacent (N : ℕ) (i j : Fin (N+1)) (h : ¬Adjacent i j) :
    spinOne N i j=0 := by
  unfold spinOne
  rw [ite_eq_right (fun h₁=>h (Or.inl h₁)),ite_eq_right (fun h₂=>h (Or.inr h₂))]

private theorem spinOne_row_bound (N : ℕ) (i : Fin (N+1)) (v : State N) :
    ((spinOne N *ᵥ v) i)^2 ≤ 2*(∑ j,(spinOne N i j*v j)^2) := by
  classical
  let T : Finset (Fin (N+1)) := Finset.univ.filter (Adjacent i)
  let l : Fin (N+1) := ⟨i.val-1,by have := i.isLt; omega⟩
  let r : Fin (N+1) := ⟨min (i.val+1) N,by omega⟩
  have hT : T⊆{l,r} := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    rcases h with h|h
    · apply Finset.mem_insert.2; right; apply Finset.mem_singleton.2
      apply Fin.ext
      have hj' := j.isLt
      change j.val=min (i.val+1) N
      omega
    · apply Finset.mem_insert.2; left
      apply Fin.ext
      change j.val=i.val-1
      omega
  have hCard : T.card≤2 := (Finset.card_le_card hT).trans Finset.card_le_two
  let f := fun j => spinOne N i j*v j
  have h (j : Fin (N+1)) (hj : ¬Adjacent i j) : f j=0 := by
    unfold f
    rw [spinOne_nonadjacent N i j hj,zero_mul]
  have hSum : (∑ j ∈ T,f j) = (spinOne N *ᵥ v) i := by
    unfold T
    rw [Finset.sum_filter]
    change (∑ j, if Adjacent i j then f j else 0)=(∑ j,f j)
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : Adjacent i j
    · rw [if_pos hj]
    · rw [if_neg hj,h j hj]
  have hSq : (∑ j ∈ T,(f j)^2)=(∑ j,(spinOne N i j*v j)^2) := by
    unfold T
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    change (if Adjacent i j then (f j)^2 else 0)=(f j)^2
    by_cases hj : Adjacent i j
    · rw [if_pos hj]
    · rw [if_neg hj,h j hj]; norm_num
  have H := sq_sum_le_card_mul_sum_sq (s:=T) (f:=f)
  rw [hSum,hSq] at H
  refine H.trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard)
    (Finset.sum_nonneg fun j _=>sq_nonneg _)

private theorem spinOne_row_squares (N : ℕ) (i : Fin (N+1)) :
    (∑ j,(spinOne N i j)^2) =
      ((((i.val+1:ℕ):ℝ)*((N-i.val:ℕ):ℝ)) +
        (i.val:ℝ)*((N+1-i.val:ℕ):ℝ))/4 := by
  classical
  let U := (((i.val+1:ℕ):ℝ)*((N-i.val:ℕ):ℝ))/4
  let D := ((i.val:ℝ)*((N+1-i.val:ℕ):ℝ))/4
  have hTerm (j : Fin (N+1)) : (spinOne N i j)^2 =
      (if i.val+1=j.val then U else 0)+(if j.val+1=i.val then D else 0) := by
    unfold spinOne
    by_cases h₁ : i.val+1=j.val <;> by_cases h₂ : j.val+1=i.val
    · omega
    · simp only [h₁,h₂,if_true,if_false,add_zero]
      exact hopping_square N i.val
    · simp only [h₁,h₂,if_true,if_false,zero_add]
      rw [hopping_square,h₂]
      have h' : N-j.val=N+1-i.val := by omega
      rw [h']
    · simp [h₁,h₂]
  have hU : (∑ j : Fin (N+1), if i.val+1=j.val then U else 0)=U := by
    by_cases h : i.val<N
    · let u : Fin (N+1) := ⟨i.val+1,by omega⟩
      rw [Finset.sum_eq_single u]
      · exact if_pos rfl
      · intro j _ hj
        apply if_neg
        intro hj'
        exact hj (Fin.ext hj'.symm)
      · simp
    · have hi : i.val=N := by have := i.isLt; omega
      have h' (j : Fin (N+1)) : ¬i.val+1=j.val := by have := j.isLt; omega
      simp [h',U,hi]
  have hD : (∑ j : Fin (N+1), if j.val+1=i.val then D else 0)=D := by
    by_cases h : (0 : ℕ) < i.val
    · let u : Fin (N+1) := ⟨i.val-1,by have := i.isLt; omega⟩
      rw [Finset.sum_eq_single u]
      · exact if_pos (by change i.val-1+1=i.val; omega)
      · intro j _ hj
        apply if_neg
        intro hj'
        apply hj
        apply Fin.ext
        change j.val=i.val-1
        omega
      · simp
    · have hi : i.val=0 := by omega
      have h' (j : Fin (N+1)) : ¬j.val+1=i.val := by omega
      simp [h',D,hi]
  simp_rw [hTerm,Finset.sum_add_distrib]
  rw [hU,hD]
  unfold U D
  ring

private theorem schwinger_row_casimir (N : ℕ) (i : Fin (N+1)) :
    2*(∑ j,(spinOne N i j)^2)+(magneticLabel i)^2=spinJ N*(spinJ N+1) := by
  rw [spinOne_row_squares]
  have h₁ : i.val≤N := Nat.le_of_lt_succ i.isLt
  have h₂ : i.val≤N+1 := h₁.trans (Nat.le_succ _)
  rw [Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_add,Nat.cast_add]
  simp only [Nat.cast_one]
  unfold magneticLabel spinJ
  ring

theorem schwinger_two_axes_bound (N : ℕ) (v : State N) :
    normSq (spinOne N *ᵥ v)+normSq (spinThree N *ᵥ v)≤
      spinJ N*(spinJ N+1)*normSq v := by
  have hH (i j : Fin (N+1)) : spinOne N i j=spinOne N j i :=
    congrFun (congrFun (spinOne_symmetric N) j) i
  have hR : normSq (spinOne N *ᵥ v)≤
      ∑ j, (2*(∑ i,(spinOne N j i)^2))*(v j)^2 := by
    have H := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin (N+1)))) =>
      spinOne_row_bound N i v)
    unfold normSq dotProduct
    simp only [← pow_two]
    calc
      _ ≤ ∑ i,2*(∑ j,(spinOne N i j*v j)^2) := H
      _ = ∑ i, ∑ j, 2*(spinOne N i j*v j)^2 := by
        simp only [Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        conv_rhs => rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [hH i j]
        ring
  have hZ : normSq (spinThree N *ᵥ v)=∑ j,(magneticLabel j)^2*(v j)^2 := by
    unfold normSq spinThree dotProduct
    simp only [Matrix.mulVec_diagonal,← pow_two,mul_pow]
  have hTotal :
      (∑ j, (2*(∑ i,(spinOne N j i)^2))*(v j)^2)+(∑ j,(magneticLabel j)^2*(v j)^2) =
      spinJ N*(spinJ N+1)*normSq v := by
    rw [← Finset.sum_add_distrib]
    unfold normSq dotProduct
    conv_rhs => rw [Finset.mul_sum]
    simp only [← pow_two]
    apply Finset.sum_congr rfl
    intro j _
    rw [← add_mul,schwinger_row_casimir]
  rw [hZ,← hTotal]
  exact add_le_add hR le_rfl

theorem actual_normalized_casimir_bound (N : ℕ) (hN : 0<N) (v : State N) :
    normSq (normalizedSpinOne N *ᵥ v)+normSq (normalizedSpinThree N *ᵥ v)≤normSq v := by
  have hz : normalizedSpinThree N = (spinRadius N)⁻¹ • spinThree N := by
    unfold normalizedSpinThree spinThree
    ext i j
    by_cases h : i=j
    · subst j
      simp [imbalance,div_eq_mul_inv,mul_comm]
    · simp [Matrix.diagonal_apply_ne,h]
  have hR : (spinRadius N)^2=spinJ N*(spinJ N+1) :=
    Real.sq_sqrt (mul_nonneg (spinJ_pos hN).le (by linarith [spinJ_pos hN]))
  have hRs : 0<(spinRadius N)^2 := pow_pos (spinRadius_pos hN) _
  unfold normalizedSpinOne
  rw [hz,Matrix.smul_mulVec,Matrix.smul_mulVec,normSq_scale,normSq_scale,← mul_add,inv_pow]
  rw [inv_mul_eq_div,(div_le_iff₀ hRs),hR,mul_comm (normSq v)]
  exact schwinger_two_axes_bound N v

#print axioms schwinger_two_axes_bound
#print axioms actual_normalized_casimir_bound
end SAQG.Full.Dynamics.DoubleArm
