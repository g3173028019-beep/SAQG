import Dynamics.DoubleArmSpinCoordinates
import Mathlib.Tactic

/-! The three finite Schwinger matrices on the original magnetic space.
The skew real matrix is -i S₂/ℏ up to axis orientation; no independent
number model or assumed spin commutation law is introduced. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1600000

def positiveMagneticHop (N : ℕ) : RealLoad N := fun i j =>
  if i.val+1=j.val then hopping N i.val else 0

def skewMagneticSpin (N : ℕ) : RealLoad N :=
  positiveMagneticHop N-(positiveMagneticHop N)ᵀ

private theorem physical_spinOne_from_hop (N : ℕ) :
    spinOne N = positiveMagneticHop N+(positiveMagneticHop N)ᵀ := by
  ext i j
  rw [Matrix.add_apply,Matrix.transpose_apply]
  unfold spinOne positiveMagneticHop
  by_cases h : i.val+1=j.val <;> by_cases H : j.val+1=i.val
  · omega
  · simp [h,H]
  · simp [h,H]
  · simp [h,H]

theorem skewMagneticSpin_transpose (N : ℕ) :
    (skewMagneticSpin N)ᵀ = -(skewMagneticSpin N) := by
  unfold skewMagneticSpin
  rw [Matrix.transpose_sub,Matrix.transpose_transpose,neg_sub]

private theorem physical_positive_hop_commutator (N : ℕ) :
    spinThree N*positiveMagneticHop N-positiveMagneticHop N*spinThree N =
      -(positiveMagneticHop N) := by
  classical
  ext i j
  unfold spinThree
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.neg_apply]
  by_cases h : i.val+1=j.val
  · simp only [positiveMagneticHop,h,if_true,magneticLabel]
    have e : (i.val:ℝ)+1=(j.val:ℝ) := by exact_mod_cast h
    linear_combination (hopping N i.val)*e
  · simp [positiveMagneticHop,h]

theorem actual_magnetic_skew_commutator (N : ℕ) :
    spinThree N*skewMagneticSpin N-skewMagneticSpin N*spinThree N = -(spinOne N) := by
  have H := physical_positive_hop_commutator N
  have HT := congrArg Matrix.transpose H
  rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_neg,
    show (spinThree N)ᵀ=spinThree N by simp [spinThree]] at HT
  let A := positiveMagneticHop N
  let Z := spinThree N
  have hT : Z*Aᵀ-Aᵀ*Z=Aᵀ := by
    calc
      _ = -(Aᵀ*Z-Z*Aᵀ) := by abel
      _ = _ := by change -(Aᵀ*Z-Z*Aᵀ)=Aᵀ; rw [HT,neg_neg]
  change Z*(A-Aᵀ)-(A-Aᵀ)*Z= -(spinOne N)
  rw [mul_sub,sub_mul]
  calc
    _ = (Z*A-A*Z)-(Z*Aᵀ-Aᵀ*Z) := by abel
    _ = _ := by rw [H,hT,physical_spinOne_from_hop]; abel

private theorem original_hopping_sq (N k : ℕ) : hopping N k^2 =
    (((k+1:ℕ):ℝ)*((N-k:ℕ):ℝ))/4 := by
  unfold hopping
  rw [div_pow,Real.sq_sqrt (by positivity)]
  norm_num

private theorem magnetic_hop_right_square (N : ℕ) :
    positiveMagneticHop N*(positiveMagneticHop N)ᵀ =
      diagonal (fun i : Fin (N+1) => (((i.val+1:ℕ):ℝ)*((N-i.val:ℕ):ℝ))/4) := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  by_cases h : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    by_cases hi : i.val < N
    · let r : Fin (N+1) := ⟨i.val+1,by omega⟩
      rw [Finset.sum_eq_single r]
      · change (if i.val+1=r.val then hopping N i.val else 0)*
          (if i.val+1=r.val then hopping N i.val else 0) = _
        rw [if_pos rfl,← pow_two,original_hopping_sq]
      · intro k _ hk
        have hne : i.val+1≠k.val := fun e=>hk (Fin.ext e.symm)
        simp [positiveMagneticHop,hne]
      · simp
    · have e : i.val=N := by have := i.isLt; omega
      have hn (k : Fin (N+1)) : i.val+1≠k.val := by have := k.isLt; omega
      rw [show N-i.val=0 by omega,Nat.cast_zero,mul_zero,zero_div]
      apply Finset.sum_eq_zero
      intro k _
      simp [positiveMagneticHop,hn k]
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : i.val+1=k.val
    · have hj : j.val+1≠k.val := by
        intro hj
        apply h
        exact Fin.ext (by omega)
      simp [positiveMagneticHop,hj]
    · simp [positiveMagneticHop,hi]

private theorem magnetic_hop_left_square (N : ℕ) :
    (positiveMagneticHop N)ᵀ*positiveMagneticHop N =
      diagonal (fun i : Fin (N+1) => ((i.val:ℝ)*((N+1-i.val:ℕ):ℝ))/4) := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  by_cases h : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    by_cases hi : 0 < i.val
    · let l : Fin (N+1) := ⟨i.val-1,by have := i.isLt; omega⟩
      have hli : l.val+1=i.val := by change i.val-1+1=i.val; omega
      have hDiff : N-l.val=N+1-i.val := by have := i.isLt; change N-(i.val-1)=N+1-i.val; omega
      rw [Finset.sum_eq_single l]
      · simp only [positiveMagneticHop,hli,if_true]
        rw [← pow_two,original_hopping_sq,hli,hDiff]
      · intro k _ hk
        have hne : k.val+1≠i.val := fun e=>hk (Fin.ext (by change k.val=i.val-1; omega))
        simp [positiveMagneticHop,hne]
      · simp
    · have e : i.val=0 := by omega
      have hn (k : Fin (N+1)) : k.val+1≠i.val := by omega
      simp [positiveMagneticHop,e,hn]
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : k.val+1=i.val
    · have hj : k.val+1≠j.val := by
        intro hj
        apply h
        exact Fin.ext (hi.symm.trans hj)
      simp [positiveMagneticHop,hj]
    · simp [positiveMagneticHop,hi]

theorem actual_full_finite_magnetic_casimir (N : ℕ) :
    (spinOne N)^2+(spinThree N)^2-(skewMagneticSpin N)^2 =
      (spinJ N*(spinJ N+1)) • (1:RealLoad N) := by
  let A := positiveMagneticHop N
  have hAlg : (A+Aᵀ)^2+(spinThree N)^2-(A-Aᵀ)^2 =
      (A*Aᵀ+Aᵀ*A)+(A*Aᵀ+Aᵀ*A)+(spinThree N)^2 := by noncomm_ring
  rw [physical_spinOne_from_hop,skewMagneticSpin,hAlg,magnetic_hop_right_square,magnetic_hop_left_square]
  classical
  unfold spinThree
  rw [Matrix.diagonal_pow]
  ext i j
  by_cases h : i=j
  · subst j
    simp only [Matrix.add_apply,Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply_eq,mul_one,Pi.pow_apply]
    have hi := Nat.le_of_lt_succ i.isLt
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hi,Nat.cast_sub (by omega : i.val ≤ N+1),Nat.cast_add,Nat.cast_one]
    unfold magneticLabel spinJ
    ring
  · simp [Matrix.diagonal_apply_ne,Matrix.one_apply_ne,h]

#print axioms actual_magnetic_skew_commutator
#print axioms actual_full_finite_magnetic_casimir
end SAQG.Full.Dynamics.DoubleArm
