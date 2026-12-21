import Dynamics.RingWeakSylvester
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! Local matrix square-root regularity on the actual positive cone.
The implicit inverse is built from the strict derivative of squaring
on the full matrix space; the physical CFC root is identified with it
only on the nonnegative cone. No regularity of an eigenbasis in the
load parameter is needed. -/
noncomputable section
open Filter Set Matrix NormedSpace SAQG.Quantum
open scoped Topology Matrix Matrix.Norms.L2Operator MatrixOrder RightActions
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

def matrixSquareSylvester (B : Mat) : Mat →L[ℝ] Mat :=
  ContinuousLinearMap.mul ℝ Mat B+(ContinuousLinearMap.mul ℝ Mat).flip B

theorem matrixSquareSylvester_apply (B X : Mat) :
    matrixSquareSylvester B X = B*X+X*B := by
  change ((ContinuousLinearMap.mul ℝ Mat) B) X+((ContinuousLinearMap.mul ℝ Mat).flip B) X = _
  rw [ContinuousLinearMap.flip_apply,ContinuousLinearMap.mul_apply',ContinuousLinearMap.mul_apply']

private theorem matrixSquareSylvester_zero (B X : Mat) (hB : B.PosDef)
    (h : B*X+X*B=0) : X=0 := by
  let U : Mat := hB.isHermitian.eigenvectorUnitary
  let μ := hB.isHermitian.eigenvalues
  let Y := Uᵀ*X*U
  have hUU : U*Uᵀ=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hD : Uᵀ*B*U = diagonal μ := support_orthonormal_diagonalization B hB
  have hd₁ : diagonal μ*Y = Uᵀ*(B*X)*U := by
    unfold Y
    rw [← hD]
    calc
      _ = Uᵀ*B*(U*Uᵀ)*X*U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU,Matrix.mul_one,Matrix.mul_assoc Uᵀ B X]
  have hd₂ : Y*diagonal μ = Uᵀ*(X*B)*U := by
    unfold Y
    rw [← hD]
    calc
      _ = Uᵀ*X*(U*Uᵀ)*B*U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU,Matrix.mul_one,Matrix.mul_assoc Uᵀ X B]
  have hY : Y*diagonal μ+diagonal μ*Y=vecMulVec (0 : ι→ℝ) (0 : ι→ℝ) := by
    rw [hd₂,hd₁,← Matrix.add_mul,← Matrix.mul_add,add_comm (X*B),h,mul_zero,zero_mul]
    ext i j
    simp [Matrix.vecMulVec_apply]
  have hy0 : Y=0 := by
    ext i j
    rw [positiveDiagonal_sylvester_entry μ (0:ι→ℝ) Y hB.eigenvalues_pos hY i j]
    simp
  calc
    X = U*Y*Uᵀ := by
      unfold Y
      calc
        X = (U*Uᵀ)*X*(U*Uᵀ) := by rw [hUU,one_mul,mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hy0,mul_zero,zero_mul]

theorem matrixSquareSylvester_injective (B : Mat) (hB : B.PosDef) :
    Function.Injective (matrixSquareSylvester B) := by
  intro X Y h
  have h0 : matrixSquareSylvester B (X-Y)=0 := by rw [map_sub,h,sub_self]
  rw [matrixSquareSylvester_apply] at h0
  exact sub_eq_zero.1 (matrixSquareSylvester_zero B (X-Y) hB h0)

def matrixSquareEquiv (B : Mat) (hB : B.PosDef) : Mat ≃L[ℝ] Mat :=
  (LinearEquiv.ofInjectiveEndo (matrixSquareSylvester B : Mat →ₗ[ℝ] Mat)
    (matrixSquareSylvester_injective B hB)).toContinuousLinearEquiv

theorem matrixSquareEquiv_apply (B : Mat) (hB : B.PosDef) (X : Mat) :
    matrixSquareEquiv B hB X = B*X+X*B := by
  change matrixSquareSylvester B X = _
  exact matrixSquareSylvester_apply B X

theorem matrixSquare_hasStrictFDerivAt (B : Mat) (hB : B.PosDef) :
    HasStrictFDerivAt (fun X : Mat => X*X) (matrixSquareEquiv B hB : Mat →L[ℝ] Mat) B := by
  have H := (hasStrictFDerivAt_id (𝕜:=ℝ) B).mul' (hasStrictFDerivAt_id (𝕜:=ℝ) B)
  rw [show (id : Mat → Mat)*id = (fun X : Mat => X*X) by rfl] at H
  have hE : (matrixSquareEquiv B hB : Mat →L[ℝ] Mat) = matrixSquareSylvester B := by
    apply ContinuousLinearMap.ext
    intro X
    change matrixSquareEquiv B hB X = matrixSquareSylvester B X
    rw [matrixSquareEquiv_apply,matrixSquareSylvester_apply]
  have hD : (id B •> ContinuousLinearMap.id ℝ Mat + ContinuousLinearMap.id ℝ Mat <• id B) =
      matrixSquareSylvester B := by
    apply ContinuousLinearMap.ext
    intro X
    change B*X+X*B = matrixSquareSylvester B X
    rw [matrixSquareSylvester_apply]
  rw [hE,← hD]
  exact H

theorem matrixRoot_square_pos (A : Mat) (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  have hP := (CFC.sqrt_nonneg A).posSemidef
  apply hP.posDef_iff_isUnit.2
  have h2 : IsUnit ((CFC.sqrt A)^2) := by
    rw [CFC.sq_sqrt A hA.posSemidef.nonneg]
    exact hA.isUnit
  exact (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).1 h2

/-- Only a relative derivative of the CFC root on the real positive
cone is asserted. The Banach-space inverse of squaring also exists
locally on nonsymmetric matrices, but is not the positive CFC root
there. -/
theorem matrixRoot_hasFDerivWithinAt (A : Mat) (hA : A.PosDef) :
    HasFDerivWithinAt CFC.sqrt
      ((matrixSquareEquiv (CFC.sqrt A) (matrixRoot_square_pos A hA)).symm : Mat →L[ℝ] Mat)
      {D : Mat | 0 ≤ D} A := by
  let B := CFC.sqrt A
  let E := matrixSquareEquiv B (matrixRoot_square_pos A hA)
  let sqM := fun X : Mat => X*X
  have hB : sqM B=A := by
    unfold sqM B
    rw [← pow_two,CFC.sq_sqrt A hA.posSemidef.nonneg]
  have HS : HasStrictFDerivAt sqM (E : Mat →L[ℝ] Mat) B :=
    matrixSquare_hasStrictFDerivAt B (matrixRoot_square_pos A hA)
  let G := HS.localInverse sqM E B
  have hG : HasFDerivAt G (E.symm : Mat →L[ℝ] Mat) A := by
    rw [← hB]
    exact HS.to_localInverse.hasFDerivAt
  have h0 : 0 ≤ A := hA.posSemidef.nonneg
  have hC : Tendsto (CFC.sqrt : Mat → Mat) (𝓝[{D : Mat | 0 ≤ D}] A) (𝓝 B) :=
    CFC.continuousOn_sqrt.continuousWithinAt h0
  have hEq : CFC.sqrt =ᶠ[𝓝[{D : Mat | 0 ≤ D}] A] G := by
    filter_upwards [hC.eventually HS.eventually_left_inverse,self_mem_nhdsWithin] with Y hY hYpos
    have hYsq : sqM (CFC.sqrt Y)=Y := by
      unfold sqM
      rw [← pow_two,CFC.sq_sqrt Y hYpos]
    change G (sqM (CFC.sqrt Y)) = CFC.sqrt Y at hY
    rw [hYsq] at hY
    exact hY.symm
  exact hG.hasFDerivWithinAt.congr_of_eventuallyEq hEq (by
    have h := HS.localInverse_apply_image
    change G (sqM B)=B at h
    rw [hB] at h
    exact h.symm)

#print axioms matrixSquareSylvester_injective
#print axioms matrixSquare_hasStrictFDerivAt
#print axioms matrixRoot_hasFDerivWithinAt
end SAQG.Full.Dynamics
