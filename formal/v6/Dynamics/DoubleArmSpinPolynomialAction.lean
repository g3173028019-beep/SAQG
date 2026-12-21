import Dynamics.DoubleArmSpinPolynomialBridge

/-! Exact direction-one intertwining for the original Schwinger
magnetic matrix. The polynomial chart's weighting is the already
verified normalized coherent-binomial column. -/
noncomputable section
open Polynomial Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1800000

private theorem hop_squared_as_counts (N k : ℕ) :
    (2*hopping N k)^2 = (((k+1:ℕ):ℝ)*((N-k:ℕ):ℝ)) := by
  rw [show 2*hopping N k=Real.sqrt (((k+1:ℕ):ℝ)*((N-k:ℕ):ℝ)) by unfold hopping; ring,
    Real.sq_sqrt (by positivity)]

theorem neighboring_scale_exact (N : ℕ) (i j : Fin (N+1)) (h : i.val+1=j.val) :
    (2*hopping N i.val)*coherentState N i=(j.val:ℝ)*coherentState N j ∧
    (2*hopping N i.val)*coherentState N j=(((N-i.val:ℕ):ℝ))*coherentState N i := by
  let A := ((i.val+1:ℕ):ℝ)
  let B := ((N-i.val:ℕ):ℝ)
  let D := (2:ℝ)^N
  let p := (N.choose i.val:ℝ)
  let q := (N.choose j.val:ℝ)
  have hC : q*A=p*B := by
    unfold q A p B
    rw [← h]
    exact_mod_cast Nat.choose_succ_right_eq N i.val
  have hP : 0≤2*hopping N i.val :=
    mul_nonneg (by norm_num) (hopping_pos (by omega : i.val<N)).le
  have hI := (coherentState_pos N i).le
  have hJ := (coherentState_pos N j).le
  have hA : 0≤A := Nat.cast_nonneg _
  have hB : 0≤B := Nat.cast_nonneg _
  have hcast : (j.val:ℝ)=A := by rw [← h]
  rw [hcast]
  constructor
  · apply (sq_eq_sq₀ (mul_nonneg hP hI) (mul_nonneg hA hJ)).1
    rw [mul_pow (2*hopping N i.val) (coherentState N i) 2,
      mul_pow A (coherentState N j) 2,hop_squared_as_counts,coherentState_sq,coherentState_sq]
    change A*B*(p/D)=A^2*(q/D)
    calc
      _ = (A/D)*(p*B) := by ring
      _ = _ := by rw [← hC]; ring
  · apply (sq_eq_sq₀ (mul_nonneg hP hJ) (mul_nonneg hB hI)).1
    rw [mul_pow (2*hopping N i.val) (coherentState N j) 2,
      mul_pow B (coherentState N i) 2,hop_squared_as_counts,coherentState_sq,coherentState_sq]
    change A*B*(q/D)=B^2*(p/D)
    calc
      _ = (B/D)*(q*A) := by ring
      _ = _ := by rw [hC]; ring

private def upRow (N : ℕ) (v : State N) (i : Fin (N+1)) : ℝ :=
  ∑ j : Fin (N+1), if i.val+1=j.val then hopping N i.val*v j else 0

private def downRow (N : ℕ) (v : State N) (i : Fin (N+1)) : ℝ :=
  ∑ j : Fin (N+1), if j.val+1=i.val then hopping N j.val*v j else 0

private theorem split_ladder_row (N : ℕ) (v : State N) (i : Fin (N+1)) :
    (spinOne N *ᵥ v) i=upRow N v i+downRow N v i := by
  unfold Matrix.mulVec dotProduct spinOne upRow downRow
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i.val+1=j.val <;> by_cases h':j.val+1=i.val
  · omega
  all_goals simp [h,h']

private theorem weighted_up_row (N : ℕ) (v : State N) (i : Fin (N+1)) :
    upRow N v i*coherentState N i =
      (((i.val+1:ℕ):ℝ)*(magneticSpinPoly N v).coeff (i.val+1))/2 := by
  by_cases h : i.val<N
  · let j : Fin (N+1) := ⟨i.val+1,by omega⟩
    have hj : i.val+1=j.val := rfl
    have hU : upRow N v i=hopping N i.val*v j := by
      unfold upRow
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hk
        apply ite_eq_right
        intro h'
        exact hk (Fin.ext h'.symm)
      · simp
    rw [hU]
    change hopping N i.val*v j*coherentState N i=((j.val:ℝ)*(magneticSpinPoly N v).coeff j.val)/2
    rw [magneticSpinPoly_coeff]
    have hH := congrArg (fun a : ℝ => a*v j) (neighboring_scale_exact N i j hj).1
    linarith only [hH]
  · have hN : N < i.val+1 := by omega
    have hU : upRow N v i=0 := by
      unfold upRow
      apply Finset.sum_eq_zero
      intro j _
      have hj := j.isLt
      rw [ite_eq_right (by omega : ¬i.val+1=j.val)]
    rw [hU,magneticSpinPoly_coeff_above N v _ hN,zero_mul,mul_zero,zero_div]

private theorem weighted_down_row (N : ℕ) (v : State N) (i : Fin (N+1)) :
    downRow N v i*coherentState N i =
      if 0 < i.val then
        ((((N:ℝ)-((i.val-1:ℕ):ℝ)))*(magneticSpinPoly N v).coeff (i.val-1))/2 else 0 := by
  by_cases h : (0 : ℕ) < i.val
  · rw [ite_eq_left h]
    let j : Fin (N+1) := ⟨i.val-1,by have := i.isLt; omega⟩
    have hj : j.val+1=i.val := by change i.val-1+1=i.val; omega
    have hD : downRow N v i=hopping N j.val*v j := by
      unfold downRow
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hk
        apply ite_eq_right
        intro h'
        apply hk
        apply Fin.ext
        change k.val=i.val-1
        omega
      · simp
    rw [hD]
    change hopping N j.val*v j*coherentState N i=(((N:ℝ)-(j.val:ℝ))*(magneticSpinPoly N v).coeff j.val)/2
    rw [magneticSpinPoly_coeff]
    have hH := congrArg (fun a : ℝ => a*v j) (neighboring_scale_exact N j i hj).2
    have hjN : j.val≤N := Nat.le_of_lt_succ j.isLt
    rw [Nat.cast_sub hjN] at hH
    linarith only [hH]
  · rw [ite_eq_right h]
    have hD : downRow N v i=0 := by
      unfold downRow
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right (by omega : ¬j.val+1=i.val)]
    rw [hD,zero_mul]

theorem physical_spinOne_polynomial_intertwines (N : ℕ) (v : State N) :
    magneticSpinPoly N (spinOne N *ᵥ v)=spinOnePolynomial N (magneticSpinPoly N v) := by
  ext n
  by_cases hn : N<n
  · rw [magneticSpinPoly_coeff_above N _ n hn]
    cases n with
    | zero => omega
    | succ n =>
      rw [coeff_spinOnePolynomial_succ,magneticSpinPoly_coeff_above N v _ (by omega : N<n+2),
        mul_zero,zero_div,add_zero]
      by_cases he : N=n
      · have he' : (N:ℝ)=(n:ℝ) := by exact_mod_cast he
        rw [he',sub_self,zero_mul,zero_div]
      · rw [magneticSpinPoly_coeff_above N v _ (by omega : N<n),mul_zero,zero_div]
  · let i : Fin (N+1) := ⟨n,by omega⟩
    change (magneticSpinPoly N (spinOne N *ᵥ v)).coeff i.val=(spinOnePolynomial N (magneticSpinPoly N v)).coeff i.val
    rw [magneticSpinPoly_coeff,split_ladder_row,add_mul,weighted_up_row,weighted_down_row]
    change ((((n+1:ℕ):ℝ)*(magneticSpinPoly N v).coeff (n+1))/2)+
      (if 0 < n then ((((N:ℝ)-((n-1:ℕ):ℝ)))*(magneticSpinPoly N v).coeff (n-1))/2 else 0)=_
    change _=(spinOnePolynomial N (magneticSpinPoly N v)).coeff n
    cases n with
    | zero =>
      rw [coeff_spinOnePolynomial_zero]
      norm_num
    | succ n =>
      rw [coeff_spinOnePolynomial_succ,ite_eq_left (by omega : 0<n+1),
        show n+1-1=n by omega,show n+1+1=n+2 by omega]
      ring

#print axioms physical_spinOne_polynomial_intertwines
end SAQG.Full.Dynamics.DoubleArm
