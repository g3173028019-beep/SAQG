import Dynamics.MatrixSqrtLocal
import Mathlib.Analysis.Matrix.Order

/-! §18.06 finite static control equations: both positive roots and the
two intervening solves are the literal ordered-body equations. No
independent oscillator is added for the control variables. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 1400000

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ]

structure DressedControlState (ι κ ν : Type*) where
  B : Matrix κ κ ℝ
  S : Matrix κ κ ℝ
  X : Matrix (ι×κ) κ ℝ
  R : Matrix κ κ ℝ
  V : Matrix κ ν ℝ

def loadedPairImpedance (H : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    Matrix (ι×κ) (ι×κ) ℝ :=
  H ⊗ₖ (1:Matrix κ κ ℝ)+(1:Matrix ι ι ℝ) ⊗ₖ B

theorem loadedPairImpedance_posDef (H : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (hH : H.PosDef) (hB : B.PosDef) :
    (loadedPairImpedance H B).PosDef :=
  (hH.kronecker Matrix.PosDef.one).add_posSemidef
    (Matrix.PosDef.one.kronecker hB).posSemidef

structure DressedControlEquations (H : Matrix ι ι ℝ) (D : Matrix κ κ ℝ)
    (EL : Matrix (ι×κ) κ ℝ) (E : Matrix κ ν ℝ) (J : Matrix ν ν ℝ)
    (C : DressedControlState ι κ ν) : Prop where
  bodyPositive : C.B.PosDef
  rootPositive : C.R.PosDef
  bodySquare : C.B*C.B=D*D
  signBody : C.S*C.B=D
  pairSolve : loadedPairImpedance H C.B*C.X=((1:Matrix ι ι ℝ) ⊗ₖ C.B)*EL
  gramSquare : C.R*C.R=(2:ℝ) • (ELᵀ*C.X)
  read : (2:ℝ) • C.V=C.R*(E+C.S*E*J)

private theorem positive_square_branch_unique (B C : Matrix κ κ ℝ)
    (hB : B.PosDef) (hC : C.PosDef) (h : B*B=C*C) : B=C := by
  have hs : B^2=C^2 := by simpa only [pow_two] using h
  calc
    B=CFC.sqrt (B^2) := (CFC.sqrt_sq B hB.posSemidef.nonneg).symm
    _=CFC.sqrt (C^2) := congrArg CFC.sqrt hs
    _=C := CFC.sqrt_sq C hC.posSemidef.nonneg

private theorem right_multiply_cancel_unit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n ℝ) (Q : Matrix n n ℝ)
    (hQ : IsUnit Q) (h : A*Q=B*Q) : A=B := by
  have hI := Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)
  have hh := congrArg (fun Y : Matrix m n ℝ => Y*Q⁻¹) h
  simpa only [Matrix.mul_assoc,hI,Matrix.mul_one] using hh

private theorem left_multiply_cancel_unit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A B : Matrix m n ℝ) (Q : Matrix m m ℝ)
    (hQ : IsUnit Q) (h : Q*A=Q*B) : A=B := by
  have hI := Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)
  have hh := congrArg (fun Y : Matrix m n ℝ => Q⁻¹*Y) h
  simpa only [←Matrix.mul_assoc,hI,Matrix.one_mul] using hh

theorem actual_dressed_positive_controls_unique
    (H : Matrix ι ι ℝ) (hH : H.PosDef)
    (D : Matrix κ κ ℝ) (EL : Matrix (ι×κ) κ ℝ)
    (E : Matrix κ ν ℝ) (J : Matrix ν ν ℝ) (A B : DressedControlState ι κ ν)
    (hA : DressedControlEquations H D EL E J A)
    (hB : DressedControlEquations H D EL E J B) : A=B := by
  have hb : A.B=B.B :=
    positive_square_branch_unique A.B B.B hA.bodyPositive hB.bodyPositive
      (hA.bodySquare.trans hB.bodySquare.symm)
  have hs : A.S=B.S := by
    apply right_multiply_cancel_unit A.S B.S A.B hA.bodyPositive.isUnit
    rw [hA.signBody,hb,hB.signBody]
  have hx : A.X=B.X := by
    let L := loadedPairImpedance H A.B
    apply left_multiply_cancel_unit A.X B.X L (loadedPairImpedance_posDef H A.B hH hA.bodyPositive).isUnit
    change loadedPairImpedance H A.B*A.X=loadedPairImpedance H A.B*B.X
    rw [hA.pairSolve,hb,hB.pairSolve]
  have hr : A.R=B.R := by
    apply positive_square_branch_unique A.R B.R hA.rootPositive hB.rootPositive
    rw [hA.gramSquare,hx,hB.gramSquare]
  have hv₂ : (2:ℝ) • A.V=(2:ℝ) • B.V := by
    rw [hA.read,hr,hs,hB.read]
  have hv : A.V=B.V := by
    ext i j
    have h := congrArg (fun M : Matrix κ ν ℝ => M i j) hv₂
    simp only [Matrix.smul_apply,smul_eq_mul] at h
    linarith only [h]
  cases A
  cases B
  congr

/-- The homogeneous first variations, ordered by the actual algebraic
constraint chain (the residual data D, H, E_L, E, J are held fixed). -/
structure DressedControlHomogeneous (H : Matrix ι ι ℝ)
    (EL : Matrix (ι×κ) κ ℝ) (E : Matrix κ ν ℝ) (J : Matrix ν ν ℝ)
    (C δ : DressedControlState ι κ ν) : Prop where
  body : C.B*δ.B+δ.B*C.B=0
  sign : δ.S*C.B+C.S*δ.B=0
  pair : loadedPairImpedance H C.B*δ.X+
    ((1:Matrix ι ι ℝ) ⊗ₖ δ.B)*(C.X-EL)=0
  root : C.R*δ.R+δ.R*C.R-(2:ℝ) • (ELᵀ*δ.X)=0
  read : (2:ℝ) • δ.V-δ.R*(E+C.S*E*J)-C.R*(δ.S*E*J)=0

theorem actual_dressed_controls_jacobian_no_kernel
    (H : Matrix ι ι ℝ) (hH : H.PosDef)
    (EL : Matrix (ι×κ) κ ℝ) (E : Matrix κ ν ℝ) (J : Matrix ν ν ℝ)
    (C δ : DressedControlState ι κ ν) (hB : C.B.PosDef) (hR : C.R.PosDef)
    (h : DressedControlHomogeneous H EL E J C δ) :
    δ.B=0 ∧ δ.S=0 ∧ δ.X=0 ∧ δ.R=0 ∧ δ.V=0 := by
  have hb : δ.B=0 := by
    apply matrixSquareSylvester_injective C.B hB
    rw [matrixSquareSylvester_apply,h.body,map_zero]
  have hs : δ.S=0 := by
    apply right_multiply_cancel_unit δ.S 0 C.B hB.isUnit
    simpa [hb] using h.sign
  have hx : δ.X=0 := by
    let L := loadedPairImpedance H C.B
    apply left_multiply_cancel_unit δ.X 0 L (loadedPairImpedance_posDef H C.B hH hB).isUnit
    have Hx := h.pair
    rw [hb] at Hx
    simpa [L] using Hx
  have hr : δ.R=0 := by
    apply matrixSquareSylvester_injective C.R hR
    rw [matrixSquareSylvester_apply,map_zero]
    simpa [hx] using h.root
  have hv : δ.V=0 := by
    have Hv := h.read
    rw [hr,hs] at Hv
    simp only [Matrix.zero_mul,Matrix.mul_zero,sub_zero] at Hv
    ext i j
    have hh := congrArg (fun M : Matrix κ ν ℝ => M i j) Hv
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hh ⊢
    linarith only [hh]
  exact ⟨hb,hs,hx,hr,hv⟩

#print axioms loadedPairImpedance_posDef
#print axioms actual_dressed_positive_controls_unique
#print axioms actual_dressed_controls_jacobian_no_kernel
end SAQG.Full.Dynamics
