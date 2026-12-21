import Dynamics.DoubleArmSpinCorePolynomial
import Dynamics.DoubleArmCoherent

/-! Finite polynomial chart of the actual magnetic basis. No
Fock limit is assumed: every state lives in the original N sector,
with the independently checked finite binomial normalization. -/
noncomputable section
open Polynomial Matrix
namespace SAQG.Full.Dynamics.DoubleArm

def magneticSpinPoly (N : ℕ) (v : State N) : ℝ[X] :=
  ∑ i, Polynomial.monomial i.val (v i*coherentState N i)

def fromMagneticSpinPoly (N : ℕ) (p : ℝ[X]) : State N :=
  fun i=>p.coeff i.val/coherentState N i

theorem magneticSpinPoly_coeff (N : ℕ) (v : State N) (i : Fin (N+1)) :
    (magneticSpinPoly N v).coeff i.val=v i*coherentState N i := by
  classical
  unfold magneticSpinPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · exact Polynomial.coeff_monomial_same i.val _
  · intro j _ hj
    exact Polynomial.coeff_monomial_of_ne _ (fun h => hj (Fin.ext h.symm))
  · simp

theorem magneticSpinPoly_coeff_above (N : ℕ) (v : State N) (n : ℕ) (hn : N<n) :
    (magneticSpinPoly N v).coeff n=0 := by
  unfold magneticSpinPoly
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  apply Polynomial.coeff_monomial_of_ne
  have hi := i.isLt
  omega

theorem magneticSpinPoly_injective (N : ℕ) : Function.Injective (magneticSpinPoly N) := by
  intro v w h
  funext i
  have hh := congrArg (fun p : ℝ[X]=>p.coeff i.val) h
  rw [magneticSpinPoly_coeff,magneticSpinPoly_coeff] at hh
  exact mul_right_cancel₀ (coherentState_pos N i).ne' hh

theorem magneticSpinPoly_of_bounded_coefficients (N : ℕ) (p : ℝ[X])
    (hp : ∀ n > N, p.coeff n=0) :
    magneticSpinPoly N (fromMagneticSpinPoly N p)=p := by
  ext n
  by_cases hn : N<n
  · rw [magneticSpinPoly_coeff_above N _ n hn,hp n hn]
  · let i : Fin (N+1) := ⟨n,by omega⟩
    change (magneticSpinPoly N (fromMagneticSpinPoly N p)).coeff i.val=p.coeff i.val
    rw [magneticSpinPoly_coeff]
    unfold fromMagneticSpinPoly
    exact div_mul_cancel₀ _ (coherentState_pos N i).ne'

theorem coeff_spinThreePolynomial (N : ℕ) (p : ℝ[X]) (n : ℕ) :
    (spinThreePolynomial N p).coeff n=((n:ℝ)-spinJ N)*p.coeff n := by
  unfold spinThreePolynomial spinJ
  rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul]
  cases n with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero,Nat.cast_zero]
    ring
  | succ n =>
    rw [Polynomial.coeff_X_mul,Polynomial.coeff_derivative]
    push_cast
    ring

theorem physical_spinThree_polynomial_intertwines (N : ℕ) (v : State N) :
    magneticSpinPoly N (spinThree N *ᵥ v)=spinThreePolynomial N (magneticSpinPoly N v) := by
  ext n
  rw [coeff_spinThreePolynomial]
  by_cases hn : N<n
  · rw [magneticSpinPoly_coeff_above N _ n hn,magneticSpinPoly_coeff_above N _ n hn,mul_zero]
  · let i : Fin (N+1) := ⟨n,by omega⟩
    change (magneticSpinPoly N (spinThree N *ᵥ v)).coeff i.val=
      ((i.val:ℝ)-spinJ N)*(magneticSpinPoly N v).coeff i.val
    rw [magneticSpinPoly_coeff,magneticSpinPoly_coeff]
    unfold spinThree magneticLabel
    rw [Matrix.mulVec_diagonal]
    ring

theorem coeff_spinOnePolynomial_zero (N : ℕ) (p : ℝ[X]) :
    (spinOnePolynomial N p).coeff 0=p.coeff 1/2 := by
  unfold spinOnePolynomial
  rw [mul_assoc (C (N:ℝ)) X p]
  simp only [Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_X_mul_zero,
    zero_mul,zero_add,sub_mul,one_mul,Polynomial.coeff_sub,Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_derivative]
  norm_num <;> ring

theorem coeff_spinOnePolynomial_succ (N : ℕ) (p : ℝ[X]) (n : ℕ) :
    (spinOnePolynomial N p).coeff (n+1)=
      ((N:ℝ)-(n:ℝ))*p.coeff n/2+((n+2:ℕ):ℝ)*p.coeff (n+2)/2 := by
  unfold spinOnePolynomial
  rw [mul_assoc (C (N:ℝ)) X p]
  simp only [Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_X_mul,
    sub_mul,one_mul,Polynomial.coeff_sub,Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_derivative]
  cases n with
  | zero => norm_num <;> ring
  | succ n =>
    rw [if_pos (by omega : (2:ℕ) ≤ n+1+1)]
    rw [show n+1+1-2+1=n+1 by omega]
    push_cast
    ring

#print axioms magneticSpinPoly_of_bounded_coefficients
#print axioms physical_spinThree_polynomial_intertwines
#print axioms coeff_spinOnePolynomial_succ
end SAQG.Full.Dynamics.DoubleArm
