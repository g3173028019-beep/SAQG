import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! §19, main.tex 5766–5795 and 5852–5864. A genuine three-term
Jacobi path walk and its principal finite compression. No moment
equality or sign of the discarded paths is given as an assumption. -/
namespace SAQG.Full.Dynamics.Fractions
open Matrix
open scoped BigOperators
noncomputable section

structure JacobiCoefficients where
  diagonal : ℕ→ℝ
  upper : ℕ→ℝ
  diagonal_nonneg : ∀ i,0≤diagonal i
  upper_nonneg : ∀ i,0≤upper i

def JacobiCoefficients.step (J : JacobiCoefficients) (v : ℕ→ℝ) (i : ℕ) : ℝ :=
  J.diagonal i*v i+J.upper i*v (i+1)+
    (if i=0 then 0 else J.upper (i-1)*v (i-1))

def JacobiCoefficients.path (J : JacobiCoefficients) : ℕ→ℕ→ℝ
  | 0 => fun i => if i=0 then 1 else 0
  | n+1 => J.step (J.path n)

def JacobiCoefficients.cutPath (J : JacobiCoefficients) (R : ℕ) : ℕ→ℕ→ℝ
  | 0 => fun i => if i<R ∧ i=0 then 1 else 0
  | n+1 => fun i => if i<R then J.step (J.cutPath R n) i else 0

theorem JacobiCoefficients.step_nonnegative (J : JacobiCoefficients) {v : ℕ→ℝ}
    (hv : ∀ i,0≤v i) (i : ℕ) :
    0≤J.step v i := by
  unfold JacobiCoefficients.step
  split <;> positivity [J.diagonal_nonneg i,J.upper_nonneg i,J.upper_nonneg (i-1),hv i,hv (i+1),hv (i-1)]

theorem JacobiCoefficients.step_mono (J : JacobiCoefficients) {v w : ℕ→ℝ}
    (h : ∀ i,v i≤w i) (i : ℕ) :
    J.step v i≤J.step w i := by
  unfold JacobiCoefficients.step
  by_cases hi : i=0
  · simp only [ite_eq_left hi]
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (h i) (J.diagonal_nonneg i))
        (mul_le_mul_of_nonneg_left (h (i+1)) (J.upper_nonneg i))) le_rfl
  · simp only [ite_eq_right hi]
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (h i) (J.diagonal_nonneg i))
        (mul_le_mul_of_nonneg_left (h (i+1)) (J.upper_nonneg i)))
      (mul_le_mul_of_nonneg_left (h (i-1)) (J.upper_nonneg (i-1)))

theorem JacobiCoefficients.path_nonnegative (J : JacobiCoefficients) (n i : ℕ) :
    0≤J.path n i := by
  induction n generalizing i with
  | zero => simp only [JacobiCoefficients.path]; split <;> norm_num
  | succ n ih => exact J.step_nonnegative ih i

theorem JacobiCoefficients.cutPath_outside (J : JacobiCoefficients) (R n i : ℕ) (hi : R ≤ i) :
    J.cutPath R n i=0 := by
  cases n <;> simp [JacobiCoefficients.cutPath,not_lt.mpr hi]

theorem JacobiCoefficients.cutPath_le_path (J : JacobiCoefficients) (R n i : ℕ) :
    0≤J.cutPath R n i ∧ J.cutPath R n i≤J.path n i := by
  induction n generalizing i with
  | zero =>
      by_cases h0 : i=0
      · subst i
        by_cases hR : 0<R <;> simp [JacobiCoefficients.cutPath,JacobiCoefficients.path,hR]
      · simp [JacobiCoefficients.cutPath,JacobiCoefficients.path,h0]
  | succ n ih =>
      by_cases hi : i<R
      · change 0≤(if i<R then J.step (J.cutPath R n) i else 0) ∧
          (if i<R then J.step (J.cutPath R n) i else 0)≤J.step (J.path n) i
        rw [ite_eq_left hi]
        exact ⟨J.step_nonnegative (fun j => (ih j).1) i,J.step_mono (fun j => (ih j).2) i⟩
      · rw [J.cutPath_outside R (n+1) i (le_of_not_gt hi)]
        exact ⟨le_rfl,J.path_nonnegative (n+1) i⟩

theorem JacobiCoefficients.path_zero_of_steps_lt_site (J : JacobiCoefficients) (n i : ℕ) (h : n < i) :
    J.path n i=0 := by
  induction n generalizing i with
  | zero => simp [JacobiCoefficients.path,show i≠0 by omega]
  | succ n ih =>
      rw [JacobiCoefficients.path,JacobiCoefficients.step,ite_eq_right (show i≠0 by omega),
        ih i (by omega),ih (i+1) (by omega),ih (i-1) (by omega)]
      ring

theorem JacobiCoefficients.cutPath_eq_path_of_return_budget
    (J : JacobiCoefficients) (R n i : ℕ) (hi : i<R) (h : n+i<2*R) :
    J.cutPath R n i=J.path n i := by
  induction n generalizing i with
  | zero => simp [JacobiCoefficients.cutPath,JacobiCoefficients.path,hi]
  | succ n ih =>
      have h0 : J.cutPath R n i=J.path n i := ih i hi (by omega)
      have h1 : J.cutPath R n (i+1)=J.path n (i+1) := by
        by_cases hy : i+1<R
        · exact ih (i+1) hy (by omega)
        · rw [J.cutPath_outside R n (i+1) (by omega),J.path_zero_of_steps_lt_site n (i+1) (by omega)]
      change (if i<R then J.step (J.cutPath R n) i else 0)=J.step (J.path n) i
      rw [ite_eq_left hi,JacobiCoefficients.step,JacobiCoefficients.step,h0,h1]
      by_cases he : i=0
      · simp only [ite_eq_left he]
      · rw [ih (i-1) (by omega) (by omega)]

def JacobiCoefficients.cutMatrix (J : JacobiCoefficients) (R : ℕ) : Matrix (Fin R) (Fin R) ℝ :=
  fun i j => if j.val=i.val then J.diagonal i.val
    else if j.val=i.val+1 then J.upper i.val
    else if j.val+1=i.val then J.upper j.val else 0

theorem JacobiCoefficients.cutMatrix_symmetric (J : JacobiCoefficients) (R : ℕ) :
    (J.cutMatrix R)ᵀ=J.cutMatrix R := by
  ext i j
  rw [Matrix.transpose_apply]
  unfold JacobiCoefficients.cutMatrix
  by_cases he : i.val=j.val
  · rw [ite_eq_left he,ite_eq_left he.symm,he]
  · have he' : j.val≠i.val := Ne.symm he
    rw [ite_eq_right he,ite_eq_right he']
    by_cases hu : i.val+1=j.val
    · have hv : j.val+1≠i.val := by omega
      rw [ite_eq_right (Ne.symm hv),ite_eq_left hu,ite_eq_left hu.symm]
    · by_cases hv : j.val+1=i.val
      · rw [ite_eq_left hv.symm,ite_eq_right (Ne.symm hu),ite_eq_left hv]
      · rw [ite_eq_right (Ne.symm hv),ite_eq_right hu,ite_eq_right (Ne.symm hu),ite_eq_right hv]

theorem JacobiCoefficients.cutMatrix_action
    (J : JacobiCoefficients) (R : ℕ) (v : ℕ→ℝ) (wall : ∀ j,R≤j→v j=0)
    (i : Fin R) :
    (J.cutMatrix R *ᵥ (fun j : Fin R => v j.val)) i=J.step v i.val := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have form (j : Fin R) :
      J.cutMatrix R i j=
        (if j=i then J.diagonal i.val else 0)+
        (if j.val=i.val+1 then J.upper i.val else 0)+
        (if j.val+1=i.val then J.upper j.val else 0) := by
    unfold JacobiCoefficients.cutMatrix
    by_cases he : j=i
    · subst j
      simp
    · have hn : j.val≠i.val := fun e => he (Fin.ext e)
      rw [ite_eq_right hn,ite_eq_right he]
      by_cases hu : j.val=i.val+1
      · have hd : j.val+1≠i.val := by omega
        simp only [ite_eq_left hu,ite_eq_right hd,zero_add,add_zero]
      · simp only [ite_eq_right hu,zero_add]
  simp_rw [form,add_mul,Finset.sum_add_distrib]
  have hd : (∑ j : Fin R,(if j=i then J.diagonal i.val else 0)*v j.val)=
      J.diagonal i.val*v i.val := by simp
  have hu : (∑ j : Fin R,(if j.val=i.val+1 then J.upper i.val else 0)*v j.val)=
      J.upper i.val*v (i.val+1) := by
    by_cases h : i.val+1<R
    · let p : Fin R := ⟨i.val+1,h⟩
      rw [Finset.sum_eq_single p]
      · simp [p]
      · intro j _ hj
        have he : j.val≠i.val+1 := fun e => hj (Fin.ext e)
        simp [he]
      · simp
    · rw [wall _ (le_of_not_gt h),mul_zero]
      apply Finset.sum_eq_zero
      intro j _
      have e : j.val≠i.val+1 := by have := j.isLt; omega
      simp [e]
  have hl : (∑ j : Fin R,(if j.val+1=i.val then J.upper j.val else 0)*v j.val)=
      (if i.val=0 then 0 else J.upper (i.val-1)*v (i.val-1)) := by
    by_cases h : i.val=0
    · rw [ite_eq_left h]
      apply Finset.sum_eq_zero
      intro j _
      have e : j.val+1≠i.val := by omega
      simp [e]
    · let p : Fin R := ⟨i.val-1,by have := i.isLt; omega⟩
      rw [Finset.sum_eq_single p,ite_eq_right h]
      · have hp : p.val+1=i.val := by change i.val-1+1=i.val; omega
        simp [hp,p]
      · intro j _ hj
        have he : j.val+1≠i.val := fun e => hj (Fin.ext (by change j.val=i.val-1; omega))
        simp [he]
      · simp
  rw [hd,hu,hl,JacobiCoefficients.step]

def firstBasis (R : ℕ) : Fin R→ℝ := fun i => if i.val=0 then 1 else 0

theorem JacobiCoefficients.cutPath_eq_compressed_power
    (J : JacobiCoefficients) (R n : ℕ) (i : Fin R) :
    J.cutPath R n i.val=(J.cutMatrix R^n *ᵥ firstBasis R) i := by
  induction n generalizing i with
  | zero => simp [JacobiCoefficients.cutPath,firstBasis,i.isLt]
  | succ n ih =>
      change (if i.val<R then J.step (J.cutPath R n) i.val else 0)=_
      rw [ite_eq_left i.isLt,pow_succ',←Matrix.mulVec_mulVec]
      rw [show (J.cutMatrix R^n *ᵥ firstBasis R)=(fun j : Fin R => J.cutPath R n j.val)
        from funext (fun j => (ih j).symm)]
      exact (J.cutMatrix_action R (J.cutPath R n) (J.cutPath_outside R n) i).symm

theorem JacobiCoefficients.compressed_first_moments
    (J : JacobiCoefficients) (R : ℕ) (hR : 0<R) (n : ℕ) :
    let i : Fin R := ⟨0,hR⟩
    let m := (J.cutMatrix R^n *ᵥ firstBasis R) i
    (0≤m ∧ m≤J.path n 0) ∧ (n<2*R→m=J.path n 0) := by
  intro i m
  have eq : J.cutPath R n 0=m := J.cutPath_eq_compressed_power R n i
  rw [←eq]
  exact ⟨J.cutPath_le_path R n 0,fun hn => J.cutPath_eq_path_of_return_budget R n 0 hR (by simpa using hn)⟩

#print axioms JacobiCoefficients.cutPath_le_path
#print axioms JacobiCoefficients.path_zero_of_steps_lt_site
#print axioms JacobiCoefficients.cutPath_eq_path_of_return_budget
#print axioms JacobiCoefficients.cutMatrix_symmetric
#print axioms JacobiCoefficients.cutMatrix_action
#print axioms JacobiCoefficients.cutPath_eq_compressed_power
#print axioms JacobiCoefficients.compressed_first_moments
end
end SAQG.Full.Dynamics.Fractions
