import Dynamics.DoubleArmSpinPolynomialAction

/-! Actual finite direction-one states obtained by the polynomial
intertwiner. Orthogonality refers to the original magnetic Hilbert
norm, not a separately postulated oscillator geometry. -/
noncomputable section
open Polynomial Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1300000

def rotatedMagneticState (N : ℕ) (i : Fin (N+1)) : State N :=
  fromMagneticSpinPoly N (C (coherentState N i)*rotatedArmPoly N i.val)

private theorem rotatedArmPoly_degree_le (N k : ℕ) (hk : k≤N) :
    (rotatedArmPoly N k).natDegree≤N := by
  have hu : (1+X:ℝ[X]).natDegree≤1 :=
    natDegree_add_le_of_degree_le (by simp) natDegree_X_le
  have hv : (1-X:ℝ[X]).natDegree≤1 :=
    natDegree_sub_le_of_le (show (1:ℝ[X]).natDegree ≤ 1 from by simp) natDegree_X_le
  unfold rotatedArmPoly
  apply (natDegree_mul_le_of_le (natDegree_pow_le_of_le (N-k) hu)
    (natDegree_pow_le_of_le k hv)).trans
  simp [Nat.sub_add_cancel hk]

theorem rotatedMagneticState_chart (N : ℕ) (i : Fin (N+1)) :
    magneticSpinPoly N (rotatedMagneticState N i) =
      C (coherentState N i)*rotatedArmPoly N i.val := by
  unfold rotatedMagneticState
  apply magneticSpinPoly_of_bounded_coefficients
  intro n hn
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt
    ((rotatedArmPoly_degree_le N i.val (Nat.le_of_lt_succ i.isLt)).trans_lt hn))

theorem rotatedMagneticState_at_origin_positive (N : ℕ) (i : Fin (N+1)) :
    0<rotatedMagneticState N i 0 := by
  unfold rotatedMagneticState fromMagneticSpinPoly
  change 0 < (C (coherentState N i)*rotatedArmPoly N i.val).coeff 0/coherentState N 0
  rw [coeff_C_mul,coeff_zero_eq_eval_zero]
  have h : (rotatedArmPoly N i.val).eval 0=1 := by simp [rotatedArmPoly]
  rw [h,mul_one]
  exact div_pos (coherentState_pos N i) (coherentState_pos N 0)

theorem magneticSpinPoly_smul (N : ℕ) (c : ℝ) (v : State N) :
    magneticSpinPoly N (c • v)=C c*magneticSpinPoly N v := by
  unfold magneticSpinPoly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.C_mul_monomial]
  congr 1
  change (c*v i)*coherentState N i=c*(v i*coherentState N i)
  ring

private theorem spinOnePolynomial_C_mul (N : ℕ) (c : ℝ) (p : ℝ[X]) :
    spinOnePolynomial N (C c*p)=C c*spinOnePolynomial N p := by
  unfold spinOnePolynomial
  rw [derivative_mul,derivative_C,zero_mul,zero_add]
  ring

private theorem spinThreePolynomial_C_mul (N : ℕ) (c : ℝ) (p : ℝ[X]) :
    spinThreePolynomial N (C c*p)=C c*spinThreePolynomial N p := by
  unfold spinThreePolynomial
  rw [derivative_mul,derivative_C,zero_mul,zero_add]
  ring

theorem rotatedMagneticState_exact_direction_one (N : ℕ) (i : Fin (N+1)) :
    spinOne N *ᵥ rotatedMagneticState N i=
      (spinJ N-(i.val:ℝ)) • rotatedMagneticState N i := by
  apply magneticSpinPoly_injective N
  rw [physical_spinOne_polynomial_intertwines,magneticSpinPoly_smul,rotatedMagneticState_chart,
    spinOnePolynomial_C_mul,rotatedArmPoly_direction_one N i.val (Nat.le_of_lt_succ i.isLt)]
  unfold spinJ
  ring

theorem rotatedMagneticState_distinct_orthogonal (N : ℕ) (i j : Fin (N+1)) (hij : i≠j) :
    rotatedMagneticState N i ⬝ᵥ rotatedMagneticState N j=0 := by
  let u := rotatedMagneticState N i
  let v := rotatedMagneticState N j
  have H := Matrix.dotProduct_transpose_mulVec (spinOne N) u v
  rw [spinOne_symmetric,rotatedMagneticState_exact_direction_one,rotatedMagneticState_exact_direction_one,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm v u] at H
  have hDiff : (i.val:ℝ)-(j.val:ℝ)≠0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show i.val≠j.val from fun hh=>hij (Fin.ext hh)))
  change u ⬝ᵥ v=0
  have hProd : ((i.val:ℝ)-(j.val:ℝ))*(u ⬝ᵥ v)=0 := by linarith only [H]
  exact (mul_eq_zero.mp hProd).resolve_left hDiff

theorem rotatedArmPoly_direction_three_zero (N : ℕ) (hN : 0<N) :
    spinThreePolynomial N (rotatedArmPoly N 0) = -C ((N:ℝ)/2)*rotatedArmPoly N 1 := by
  have e : (1+X:ℝ[X])^N=(1+X)^(N-1)*(1+X) := by
    conv_lhs => rw [show N=N-1+1 by omega,pow_succ]
  have eD : ((1+X:ℝ[X])^N).derivative=C (N:ℝ)*(1+X)^(N-1) := by
    rw [derivative_pow]
    simp
  unfold spinThreePolynomial rotatedArmPoly
  simp only [Nat.sub_zero,pow_zero,mul_one,pow_one]
  rw [eD,e,show C ((N:ℝ)/2)=C (N:ℝ)*C (1/2:ℝ) by rw [← map_mul]; congr 1; ring]
  have hTwo : C (2:ℝ)=(2:ℝ[X]) := by
    calc C (2:ℝ)=C ((1:ℝ)+1) := by norm_num
         _ = 2 := by rw [map_add,map_one]; norm_num
  have hc : C (1/2:ℝ)*(2:ℝ[X])=1 := by
    rw [← hTwo,← map_mul]
    norm_num
  linear_combination (-(C (N:ℝ))*X*(1+X)^(N-1))*hc

/-- The actual edge of the transverse spin at the polarized vacuum. -/
theorem rotatedMagneticState_direction_three_zero (N : ℕ) (hN : 0<N) :
    let i : Fin (N+1) := 0
    let r : Fin (N+1) := ⟨1,by omega⟩
    spinThree N *ᵥ rotatedMagneticState N i=
      -((hopping N 0) • rotatedMagneticState N r) := by
  intro i r
  have hr : i.val+1=r.val := rfl
  have H := (neighboring_scale_exact N i r hr).2
  have hc : C (coherentState N i)*C ((N:ℝ)/2)=C (hopping N 0)*C (coherentState N r) := by
    rw [← map_mul,← map_mul]
    congr 1
    change (2*hopping N 0)*coherentState N r=(N:ℝ)*coherentState N i at H
    linarith only [H]
  apply magneticSpinPoly_injective N
  rw [physical_spinThree_polynomial_intertwines,rotatedMagneticState_chart,spinThreePolynomial_C_mul]
  change C (coherentState N i)*spinThreePolynomial N (rotatedArmPoly N 0)=_
  rw [rotatedArmPoly_direction_three_zero N hN]
  have hMap (v : State N) : magneticSpinPoly N (-v)= -magneticSpinPoly N v := by
    unfold magneticSpinPoly
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← map_neg]
    congr 1
    change (-v k)*coherentState N k=-(v k*coherentState N k)
    ring
  rw [hMap,magneticSpinPoly_smul,rotatedMagneticState_chart]
  change C (coherentState N i)*(-C ((N:ℝ)/2)*rotatedArmPoly N 1)=
    -(C (hopping N 0)*(C (coherentState N r)*rotatedArmPoly N 1))
  rw [neg_mul,mul_neg,← mul_assoc,hc]
  ring

/-- Exact physical tridiagonal step transverse to the polarized
direction-one eigenstates, including their coherent normalization. -/
theorem rotatedMagneticState_direction_three_interior (N : ℕ) (i : Fin (N+1))
    (hi₀ : 0 < i.val) (hiN : i.val < N) :
    let l : Fin (N+1) := ⟨i.val-1,by omega⟩
    let r : Fin (N+1) := ⟨i.val+1,by omega⟩
    spinThree N *ᵥ rotatedMagneticState N i=
      -((hopping N l.val) • rotatedMagneticState N l+(hopping N i.val) • rotatedMagneticState N r) := by
  intro l r
  have hl : l.val+1=i.val := by change i.val-1+1=i.val; omega
  have hr : i.val+1=r.val := rfl
  have hL := (neighboring_scale_exact N l i hl).1
  have hR := (neighboring_scale_exact N i r hr).2
  have hLc : C (coherentState N i)*C (1/2:ℝ)*C (i.val:ℝ)=C (hopping N l.val)*C (coherentState N l) := by
    rw [← map_mul,← map_mul,← map_mul]
    congr 1
    linarith only [hL]
  have hRc : C (coherentState N i)*C (1/2:ℝ)*C ((N-i.val:ℕ):ℝ)=C (hopping N i.val)*C (coherentState N r) := by
    rw [← map_mul,← map_mul,← map_mul]
    congr 1
    linarith only [hR]
  apply magneticSpinPoly_injective N
  rw [physical_spinThree_polynomial_intertwines,rotatedMagneticState_chart,spinThreePolynomial_C_mul,
    rotatedArmPoly_direction_three_interior N i.val hi₀ hiN]
  have hMap (u v : State N) : magneticSpinPoly N (-(u+v)) = -(magneticSpinPoly N u+magneticSpinPoly N v) := by
    classical
    unfold magneticSpinPoly
    rw [← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← map_add,← map_neg]
    congr 1
    change -(u k+v k)*coherentState N k= -(u k*coherentState N k+v k*coherentState N k)
    ring
  rw [hMap,magneticSpinPoly_smul,magneticSpinPoly_smul,rotatedMagneticState_chart,rotatedMagneticState_chart]
  rw [mul_neg,← mul_assoc]
  change -(C (coherentState N i)*C (1/2:ℝ)*
      (C ((N-i.val:ℕ):ℝ)*rotatedArmPoly N r.val+C (i.val:ℝ)*rotatedArmPoly N l.val)) = _
  rw [mul_add,← mul_assoc,← mul_assoc,hLc,hRc]
  ring

#print axioms rotatedMagneticState_exact_direction_one
#print axioms rotatedMagneticState_distinct_orthogonal
#print axioms rotatedArmPoly_direction_three_zero
#print axioms rotatedMagneticState_direction_three_interior
#print axioms rotatedMagneticState_direction_three_zero
end SAQG.Full.Dynamics.DoubleArm
