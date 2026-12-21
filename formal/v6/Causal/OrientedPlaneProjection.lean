import Causal.BoundaryAllHinges
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Projecting the two wedge rays orthogonally away from the hinge does
not change the signed four-volume of the ordered tangent/ray frame.
A positive circuit order may therefore be chosen on the actual ordered
simplex displacement columns before doing either Gram projection. -/
namespace SAQG.Causal
open Matrix
noncomputable section

def shearRayColumn (M : Matrix (Fin 4) (Fin 4) ℝ) (dst src : Fin 4) (a : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  M.updateCol dst (fun i => M i dst+a*M i src)

theorem shear_ray_column_orientation (M : Matrix (Fin 4) (Fin 4) ℝ)
    (dst src : Fin 4) (h : dst≠src) (a : ℝ) :
    (shearRayColumn M dst src a).det=M.det := by
  exact Matrix.det_updateCol_add_smul_self M h a

/-- The tangent columns are 0,1. Choosing p,q,r,s as the two inverse-Gram
projection vectors yields the normal-frame columns. The determinant proof
holds for all coefficients, so no target angle or orientation is assumed. -/
def projectedFrame (M : Matrix (Fin 4) (Fin 4) ℝ) (p q r s : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  shearRayColumn (shearRayColumn (shearRayColumn (shearRayColumn M 2 0 (-p)) 2 1 (-q)) 3 0 (-r)) 3 1 (-s)


theorem projected_frame_columns (M : Matrix (Fin 4) (Fin 4) ℝ)
    (p q r s : ℝ) (i : Fin 4) :
    projectedFrame M p q r s i 0 = M i 0 ∧
    projectedFrame M p q r s i 1 = M i 1 ∧
    projectedFrame M p q r s i 2 = M i 2 - p*M i 0 - q*M i 1 ∧
    projectedFrame M p q r s i 3 = M i 3 - r*M i 0 - s*M i 1 := by
  norm_num [projectedFrame,shearRayColumn,Matrix.updateCol_apply,sub_eq_add_neg]

theorem hinge_projection_preserves_orientation (M : Matrix (Fin 4) (Fin 4) ℝ)
    (p q r s : ℝ) : (projectedFrame M p q r s).det = M.det := by
  unfold projectedFrame
  rw [shear_ray_column_orientation _ _ _ (by decide),
    shear_ray_column_orientation _ _ _ (by decide),
    shear_ray_column_orientation _ _ _ (by decide),
    shear_ray_column_orientation _ _ _ (by decide)]

def flipWedgeRays (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  M.submatrix id (Equiv.swap 2 3)

theorem flip_wedge_rays_inverts_orientation (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (flipWedgeRays M).det = -M.det := by
  unfold flipWedgeRays
  rw [Matrix.det_permute',Equiv.Perm.sign_swap (by decide : (2:Fin 4)≠3)]
  norm_num

def positiveCircuitWedgeFrame (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  if 0<M.det then M else flipWedgeRays M

theorem extracted_positive_circuit_before_and_after_projection
    (M : Matrix (Fin 4) (Fin 4) ℝ) (n : M.det≠0) (p q r s : ℝ) :
    0<(projectedFrame (positiveCircuitWedgeFrame M) p q r s).det := by
  rw [hinge_projection_preserves_orientation]
  unfold positiveCircuitWedgeFrame
  split
  · assumption
  · rw [flip_wedge_rays_inverts_orientation]
    rename_i hn
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) n)

#print axioms hinge_projection_preserves_orientation
#print axioms extracted_positive_circuit_before_and_after_projection
end
end SAQG.Causal

