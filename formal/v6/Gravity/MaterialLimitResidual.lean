import Quantum.MaterialRankClosure
import Mathlib.LinearAlgebra.Matrix.Block

/-! Source §9.4 limiting residual array: exact small linear solve of
the width and latitude rows, determinant in the actual (t,x,z,y)
order, and timelike margin. This does not assert convergence of the
real launched immersion to that array. -/
open Matrix
open scoped Matrix
namespace SAQG.Quantum.MaterialRankClosure
noncomputable section

def residualR₀ (v l m : ℝ) : ℝ := 1/(2*v*(v*l-m))

/-- Once the other source contractions vanish, the width and latitude
rows fix the two displayed entries of the manuscript's limiting C. -/
theorem solve_limit_width_latitude (v l m Cxz Czz : ℝ) (hv : v≠0) (hvlm : v*l-m≠0)
    (hW : 1+2*v*m*Cxz+v^2*Czz=0) (hL : 2*l*Cxz+Czz=0) :
    Cxz=residualR₀ v l m ∧ Czz= -2*l*residualR₀ v l m := by
  have hZ : Czz= -2*l*Cxz := by linarith only [hL]
  have hX : (2*v*(v*l-m))*Cxz=1 := by
    rw [hZ] at hW
    nlinarith only [hW]
  have hn : 2*v*(v*l-m)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) hv) hvlm
  have r : Cxz=residualR₀ v l m := by
    unfold residualR₀
    apply (eq_div_iff hn).2
    simpa only [mul_comm] using hX
  exact ⟨r,by rw [← r]; exact hZ⟩

/-- Rows selected exactly in the manuscript's order (t,x,z,y). -/
def limitingResidualArray (r l g : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,g; 0,0,r,0; 0,r,-2*l*r,0; g,0,0,0]

private def residualOrder : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).trans
    ((Equiv.swap (1:Fin 4) 2).trans (Equiv.swap (2:Fin 4) 3))

private theorem residual_group_blocks (r l g : ℝ) :
    (limitingResidualArray r l g).submatrix residualOrder residualOrder =
      Matrix.fromBlocks (!![1,g;g,0] : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        !![0,r;r,-2*l*r] := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;> rfl

theorem limitingResidualArray_det (r l g : ℝ) :
    (limitingResidualArray r l g).det=r^2*g^2 := by
  rw [← Matrix.det_submatrix_equiv_self residualOrder, residual_group_blocks,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, Matrix.det_fin_two]
  simp
  ring

theorem source_limit_invertible (v l m ζ D : ℝ) (hv : v≠0) (hm : v*l-m≠0)
    (hζ : ζ≠0) (hD : D≠0) :
    0 < (limitingResidualArray (residualR₀ v l m) l (ζ/D)).det := by
  rw [limitingResidualArray_det]
  have hr : residualR₀ v l m≠0 :=
    one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hv) hm)
  exact mul_pos (sq_pos_of_ne_zero hr) (sq_pos_of_ne_zero (div_ne_zero hζ hD))

theorem source_limit_vector_timelike (S ζ D δ : ℝ) (hS : 0<S)
    (hδ : 0<δ) (hD : δ≤D) (hζ : |ζ|<δ/S) :
    -1+S^2*(ζ/D)^2<0 := by
  have Dpos : 0<D := lt_of_lt_of_le hδ hD
  have hND : |ζ| * S < D := lt_of_lt_of_le ((lt_div_iff₀ hS).mp hζ) hD
  have h1 : |ζ| * S/D<1 := (div_lt_iff₀ Dpos).2 (by simpa using hND)
  have hN : 0≤|ζ| * S/D := by positivity
  have hsq : (|ζ| * S/D)^2<1^2 := (sq_lt_sq₀ hN (by norm_num : 0≤(1:ℝ))).2 h1
  rw [div_pow,mul_pow,sq_abs] at hsq
  rw [div_pow]
  nlinarith only [hsq,show S^2*(ζ^2/D^2)=(ζ^2*S^2)/D^2 by ring]

#print axioms solve_limit_width_latitude
#print axioms limitingResidualArray_det
#print axioms source_limit_invertible
#print axioms source_limit_vector_timelike
end
end SAQG.Quantum.MaterialRankClosure

