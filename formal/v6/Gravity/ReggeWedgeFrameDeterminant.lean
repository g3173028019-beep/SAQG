import Gravity.ReggeWedgeDeterminantMargins
import Mathlib.LinearAlgebra.Matrix.Block

/-! Algebraic transfer from the normalized physical cell vertex spokes
to the marked normal representatives. Hinge tangent shifts contribute
unit triangular columns; only the actual two conormal coefficients
change the Lorentz cell Gram determinant. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 800000

def wedgeCoordinateFrame (x : Fin 4→Fin 4→ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => x j i

def wedgeSpokeChange (r s a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,a,c; 0,1,b,d; 0,0,r,0; 0,0,0,s]

theorem wedgeSpokeChange_det (r s a b c d : ℝ) :
    (wedgeSpokeChange r s a b c d).det=r*s := by
  have h : (wedgeSpokeChange r s a b c d).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  rw [Matrix.det_of_isUpperTriangular h,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,
    Fin.prod_univ_succ]
  norm_num [wedgeSpokeChange]

theorem wedgeCoordinateFrame_spoke_change (x y : Fin 4→Fin 4→ℝ) (r s a b c d : ℝ)
    (h₀ : y 0=x 0) (h₁ : y 1=x 1)
    (h₂ : y 2=r • x 2+a • x 0+b • x 1)
    (h₃ : y 3=s • x 3+c • x 0+d • x 1) :
    wedgeCoordinateFrame y=wedgeCoordinateFrame x*wedgeSpokeChange r s a b c d := by
  ext i j
  fin_cases j <;>
    norm_num [wedgeCoordinateFrame,wedgeSpokeChange,Matrix.mul_apply,
      Fin.sum_univ_succ,h₀,h₁,h₂,h₃,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem wedgeCoordinateFrame_det_spoke_change (x y : Fin 4→Fin 4→ℝ) (r s a b c d : ℝ)
    (h₀ : y 0=x 0) (h₁ : y 1=x 1)
    (h₂ : y 2=r • x 2+a • x 0+b • x 1)
    (h₃ : y 3=s • x 3+c • x 0+d • x 1) :
    (wedgeCoordinateFrame y).det=(wedgeCoordinateFrame x).det*(r*s) := by
  rw [wedgeCoordinateFrame_spoke_change x y r s a b c d h₀ h₁ h₂ h₃,Matrix.det_mul,
    wedgeSpokeChange_det]

def wedgeGramInFrame (G : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4→Fin 4→ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (wedgeCoordinateFrame x)ᵀ*G*wedgeCoordinateFrame x

theorem wedgeGramInFrame_det (G : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4→Fin 4→ℝ) :
    (wedgeGramInFrame G x).det=(wedgeCoordinateFrame x).det^2*G.det := by
  unfold wedgeGramInFrame
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

theorem wedgeGramInFrame_det_spoke_change
    (G : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4→Fin 4→ℝ) (r s a b c d : ℝ)
    (h₀ : y 0=x 0) (h₁ : y 1=x 1)
    (h₂ : y 2=r • x 2+a • x 0+b • x 1)
    (h₃ : y 3=s • x 3+c • x 0+d • x 1) :
    (wedgeGramInFrame G y).det=(r*s)^2*(wedgeGramInFrame G x).det := by
  rw [wedgeGramInFrame_det,wedgeGramInFrame_det,
    wedgeCoordinateFrame_det_spoke_change x y r s a b c d h₀ h₁ h₂ h₃]
  ring

#print axioms wedgeCoordinateFrame_det_spoke_change
#print axioms wedgeGramInFrame_det_spoke_change
end
end SAQG.Sections.Gravity.ReggeInterpolation
