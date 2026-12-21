import Quantum.Triplet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.LinearCombination

/-! Actual compact reference path and its metric in the §9 laboratory target.
All derivatives here are ordinary real parameter derivatives of finite
matrix exponentials, not analytic extensions in time or an immersion claim. -/
open Matrix NormedSpace
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace SAQG.Quantum.CompactReference
noncomputable section
set_option maxHeartbeats 480000

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ
local notation "I₀" => Complex.I

def c : ℂ := (Real.sqrt (3/8):ℝ)
theorem c_sq : c^2 = (3/8:ℂ) := by
  rw [c,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3/8)]
  norm_num

def t3 : M3 := diagonal ![I₀/2,-I₀/2,0]
def t2 : M3 := !![0,1/2,0; -1/2,0,0; 0,0,0]
def A : M3 := !![0,0,I₀*c; 0,0,I₀*c; I₀*c,I₀*c,0]
def Q : M3 := A+t3
def T0 (κ : ℝ) : M3 :=
  diagonal ![I₀/(Real.sqrt (6*κ):ℂ), I₀/(Real.sqrt (6*κ):ℂ), -2*I₀/(Real.sqrt (6*κ):ℂ)]

def frame : M3 := !![-2*c,6*c,-2*c; 2*c,2*c,-6*c; 1,3,3]
def diagQ : M3 := diagonal ![0,I₀,-I₀]

theorem frame_determinant : frame.det = -48 := by
  rw [Matrix.det_fin_three]
  simp [frame]
  linear_combination -128*c_sq

private theorem frame_unit : IsUnit frame := by
  rw [Matrix.isUnit_iff_isUnit_det,frame_determinant]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

private theorem frame_det_unit : IsUnit frame.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp frame_unit

theorem actual_spectral_frame : Q*frame = frame*diagQ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q,A,t3,frame,diagQ,Matrix.diagonal_apply,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> simp [c_sq] <;> ring

theorem actual_similarity : Q = frame*diagQ*frame⁻¹ := by
  rw [← actual_spectral_frame,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ frame_det_unit,Matrix.mul_one]

theorem actual_characteristic_determinant (z : ℂ) :
    (z • (1:M3)-Q).det=z*(z-I₀)*(z+I₀) := by
  have he : z • (1:M3)-Q=frame*(z • (1:M3)-diagQ)*frame⁻¹ := by
    nth_rewrite 1 [actual_similarity]
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.mul_nonsing_inv _ frame_det_unit]
  have hd : frame.det*(frame⁻¹).det=1 := by
    rw [← Matrix.det_mul,Matrix.mul_nonsing_inv _ frame_det_unit,Matrix.det_one]
  rw [he,Matrix.det_mul,Matrix.det_mul,mul_right_comm,hd,one_mul]
  rw [show z • (1:M3)-diagQ=diagonal ![z,z-I₀,z+I₀] by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagQ],
    Matrix.det_diagonal]
  simp [Fin.prod_univ_succ,mul_assoc]

theorem exactly_three_spectral_values (z : ℂ) :
    (z • (1:M3)-Q).det=0 ↔ z=0 ∨ z=I₀ ∨ z= -I₀ := by
  rw [actual_characteristic_determinant,mul_eq_zero,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]
  tauto

def E (X : M3) (y : ℝ) : M3 := exp (y • X)
def P0 (y : ℝ) : M3 := E Q y*E t3 (-y)
def Ws : M3 := diagonal ![-1,-1,1]
def Ad (X Y : M3) (y : ℝ) : M3 := E X y*Y*E X (-y)
def J (y : ℝ) : M3 := Ad t3 A y

theorem real_smul_matrix (y : ℝ) (X : M3) :
    y • X=(y:ℂ) • X := by
  ext i j
  exact Complex.real_smul

theorem E_add (X : M3) (x y : ℝ) : E X (x+y)=E X x*E X y := by
  rw [E,add_smul,Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left x |>.smul_right y)]
  rfl

theorem E_zero (X : M3) : E X 0=1 := by simp [E]

theorem E_cancel (X : M3) (y : ℝ) : E X y*E X (-y)=1 := by
  rw [← E_add,add_neg_cancel,E_zero]

theorem E_cancel' (X : M3) (y : ℝ) : E X (-y)*E X y=1 := by
  simpa only [neg_neg] using E_cancel X (-y)

theorem E_commutes_generator (X : M3) (y : ℝ) : Commute (E X y) X :=
  ((Commute.refl X).smul_left y).exp_left

theorem E_diagonal (d : Fin 3 → ℂ) (y : ℝ) :
    E (diagonal d) y=diagonal (fun i => Complex.exp ((y:ℂ)*d i)) := by
  unfold E
  rw [real_smul_matrix,← Matrix.diagonal_smul,Matrix.exp_diagonal]
  simp [Complex.exp_eq_exp_ℂ]

theorem E_similarity (X U D : M3) (hU : IsUnit U) (hs : X=U*D*U⁻¹) (y : ℝ) :
    E X y=U*E D y*U⁻¹ := by
  unfold E
  rw [hs,← Matrix.smul_mul,← Matrix.mul_smul,Matrix.exp_conj _ _ hU]

theorem spectral_period : E Q (2*Real.pi)=1 := by
  rw [E_similarity Q frame diagQ frame_unit actual_similarity,diagQ,E_diagonal]
  have h : (diagonal (fun i : Fin 3 => Complex.exp (((2*Real.pi:ℝ):ℂ)*(![0,I₀,-I₀]:Fin 3→ℂ) i))) = 1 := by
    rw [← Matrix.diagonal_one]
    congr
    funext i
    fin_cases i <;>
      simp [Complex.exp_two_pi_mul_I,Complex.exp_neg,mul_neg]
  change frame*(diagonal (fun i : Fin 3 => Complex.exp (((2*Real.pi:ℝ):ℂ)*(![0,I₀,-I₀]:Fin 3→ℂ) i)))*frame⁻¹=1
  rw [h,Matrix.mul_one,Matrix.mul_nonsing_inv _ frame_det_unit]

theorem return_block : E t3 (-(2*Real.pi))=Ws := by
  rw [t3,E_diagonal,Ws]
  congr
  funext i
  fin_cases i
  · change Complex.exp (((-(2*Real.pi):ℝ):ℂ)*(I₀/2)) = -1
    rw [show ((-(2*Real.pi):ℝ):ℂ)*(I₀/2)=-((Real.pi:ℂ)*I₀) by push_cast; ring,
      Complex.exp_neg_pi_mul_I]
  · change Complex.exp (((-(2*Real.pi):ℝ):ℂ)*(-I₀/2)) = -1
    rw [show ((-(2*Real.pi):ℝ):ℂ)*(-I₀/2)=(Real.pi:ℂ)*I₀ by push_cast; ring,
      Complex.exp_pi_mul_I]
  · simp

theorem actual_right_return (y : ℝ) : P0 (y+2*Real.pi)=P0 y*Ws := by
  unfold P0
  rw [show y+2*Real.pi=y+(2*Real.pi) by ring,
    neg_add,E_add Q,E_add t3,spectral_period,return_block,Matrix.mul_one,Matrix.mul_assoc]

def P0Inverse (y : ℝ) : M3 := E t3 y*E Q (-y)

theorem actual_inverse (y : ℝ) : P0Inverse y*P0 y=1 ∧ P0 y*P0Inverse y=1 := by
  constructor
  · unfold P0 P0Inverse
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (E Q _),E_cancel',Matrix.one_mul,E_cancel]
  · unfold P0 P0Inverse
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (E t3 _),E_cancel',Matrix.one_mul,E_cancel]

theorem E_derivative (X : M3) (y : ℝ) :
    HasDerivAt (E X) (E X y*X) y :=
  hasDerivAt_exp_smul_const X y

theorem actual_path_derivative (y : ℝ) :
    HasDerivAt P0 (E Q y*A*E t3 (-y)) y := by
  have hL := E_derivative Q y
  have he : (fun t => E t3 (-t)) = E (-t3) := by
    funext t
    simp [E,neg_smul,smul_neg]
  have hR : HasDerivAt (fun t => E t3 (-t)) (-(E t3 (-y)*t3)) y := by
    rw [he,congrFun he y,← Matrix.mul_neg]
    exact E_derivative (-t3) y
  have h := hL.fun_mul hR
  change HasDerivAt P0 _ y at h
  have hC := (E_commutes_generator t3 (-y)).eq
  convert h using 1
  simp only [Q,hC,Matrix.mul_neg]
  noncomm_ring

theorem actual_left_current (y : ℝ) :
    P0Inverse y*deriv P0 y=J y := by
  rw [(actual_path_derivative y).deriv,P0Inverse,J,Ad]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E Q (-y)) (E Q y),E_cancel',Matrix.one_mul]

/-- Pairing is the real line element as it acts on skew-Hermitian currents. -/
def pair (κ : ℝ) (X Y : M3) : ℝ := -κ*(X*Y).trace.re
def normSq (κ : ℝ) (X : M3) : ℝ := pair κ X X

theorem pair_symm (κ : ℝ) (X Y : M3) : pair κ X Y=pair κ Y X := by
  rw [pair,pair,Matrix.trace_mul_comm]

theorem pair_add_left (κ : ℝ) (X Y Z : M3) :
    pair κ (X+Y) Z=pair κ X Z+pair κ Y Z := by
  simp [pair,Matrix.add_mul,Matrix.trace_add]
  ring

theorem pair_add_right (κ : ℝ) (X Y Z : M3) :
    pair κ X (Y+Z)=pair κ X Y+pair κ X Z := by
  rw [pair_symm κ X,pair_add_left,pair_symm κ Y,pair_symm κ Z]

theorem pair_smul_left (κ r : ℝ) (X Y : M3) :
    pair κ (r • X) Y=r*pair κ X Y := by
  rw [pair,pair,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem pair_smul_right (κ r : ℝ) (X Y : M3) :
    pair κ X (r • Y)=r*pair κ X Y := by
  rw [pair_symm κ X,pair_smul_left,pair_symm κ Y]

theorem pair_conjugation (κ : ℝ) (B C X Y : M3) (h : C*B=1) :
    pair κ (B*X*C) (B*Y*C)=pair κ X Y := by
  unfold pair
  have hm : (B*X*C)*(B*Y*C)=B*(X*Y)*C := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C B,h,Matrix.one_mul]
  rw [hm,Matrix.trace_mul_cycle,h,Matrix.one_mul]

theorem pair_Ad (κ : ℝ) (B X Y : M3) (y : ℝ) :
    pair κ (Ad B X y) (Ad B Y y)=pair κ X Y :=
  pair_conjugation κ _ _ X Y (E_cancel' B y)

def lower (i : Fin 3) : Bool := decide (i=2)
def Block (X : M3) : Prop := ∀ i j, lower i≠lower j → X i j=0
def Off (X : M3) : Prop := ∀ i j, lower i=lower j → X i j=0

theorem diag_block (d : Fin 3 → ℂ) : Block (diagonal d) := by
  intro i j h
  exact diagonal_apply_ne _ (fun h' => h (congrArg lower h'))

theorem block_mul {X Y : M3} (hX : Block X) (hY : Block Y) : Block (X*Y) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : lower i=lower k
  · rw [hY k j (fun e => h (hk.trans e)),mul_zero]
  · rw [hX i k hk,zero_mul]

theorem A_off : Off A := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [lower,A] at *

theorem actual_J_off (y : ℝ) : Off (J y) := by
  unfold J Ad
  rw [t3,E_diagonal,E_diagonal]
  intro i j h
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal,A_off i j h]

theorem trace_block_off (X Y : M3) (hX : Off X) (hY : Block Y) :
    (X*Y).trace=0 := by
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro i _
  change (X*Y) i i=0
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : lower i=lower j
  · rw [hX i j h,zero_mul]
  · rw [hY j i (Ne.symm h),mul_zero]

theorem actual_J_block_orthogonal (κ y : ℝ) (X : M3) (hX : Block X) :
    pair κ (J y) X=0 := by
  simp [pair,trace_block_off _ _ (actual_J_off y) hX]

theorem A_trace_square : (A*A).trace = -(3/2:ℂ) := by
  simp [Matrix.trace,A,Fin.sum_univ_succ,mul_assoc]
  ring_nf
  have hi : I₀^2=(-1:ℂ) := Complex.I_sq
  rw [hi,c_sq]
  ring

theorem actual_J_norm (κ y : ℝ) : normSq κ (J y)=3*κ/2 := by
  rw [normSq,J,pair_Ad,pair,A_trace_square]
  norm_num
  ring

end

#print axioms actual_spectral_frame
#print axioms actual_characteristic_determinant
#print axioms exactly_three_spectral_values
#print axioms actual_right_return
#print axioms actual_path_derivative
#print axioms actual_left_current
#print axioms actual_J_block_orthogonal
#print axioms actual_J_norm

end SAQG.Quantum.CompactReference

