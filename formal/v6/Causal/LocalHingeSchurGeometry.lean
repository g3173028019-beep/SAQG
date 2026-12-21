import Causal.SchurConormalFactor
import Causal.RegisteredGramRebase

/-! Orthogonal hinge projection and the corresponding inverse-metric
pair, in the *marked* edge basis of the actual length table. -/
namespace SAQG.Causal.FacetTransport
open Matrix
open scoped Matrix BigOperators
noncomputable section

def tangentMark (i : Fin 2) : Fin 4 := i.castAdd 2
def rayMark (i : Fin 2) : Fin 4 := i.natAdd 2

def localTangentBlock (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M.submatrix tangentMark tangentMark
def localUpperBlock (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M.submatrix tangentMark rayMark
def localLowerBlock (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M.submatrix rayMark tangentMark
def localRayBlock (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M.submatrix rayMark rayMark

def localHingeScalarProjection (M : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 2) : ℝ :=
  let i := rayMark a
  let j := rayMark b
  M i j-(M 1 1*M i 0*M 0 j-M 0 1*(M i 0*M 1 j+M i 1*M 0 j)+M 0 0*M i 1*M 1 j)/
    (M 0 0*M 1 1-(M 0 1)^2)

theorem local_tangent_det_scalar (M : Matrix (Fin 4) (Fin 4) ℝ) (sym : Mᵀ=M) :
    (localTangentBlock M).det=M 0 0*M 1 1-(M 0 1)^2 := by
  have sym' : M 1 0=M 0 1 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 1) sym
  rw [Matrix.det_fin_two]
  change M 0 0*M 1 1-M 0 1*M 1 0=_
  rw [sym',pow_two]

theorem local_tangent_inverse_scalar (M : Matrix (Fin 4) (Fin 4) ℝ) (sym : Mᵀ=M)
    (pos : (localTangentBlock M).det≠0) :
    let Δ := (localTangentBlock M).det
    (localTangentBlock M)⁻¹=!![M 1 1/Δ,-M 0 1/Δ; -M 0 1/Δ,M 0 0/Δ] := by
  have sym' : M 1 0=M 0 1 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 1) sym
  have Z : localTangentBlock M=!![M 0 0,M 0 1;M 0 1,M 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact sym'
  have q : (M 0 1)^2-M 0 0*M 1 1 ≠ 0 := by
    rw [local_tangent_det_scalar M sym] at pos
    intro e
    apply pos
    linarith
  dsimp only
  rw [local_tangent_det_scalar M sym,Z,actual_ray_gram_inverse _ _ _ q]
  have negden : (M 0 1)^2-M 0 0*M 1 1=-(M 0 0*M 1 1-(M 0 1)^2) := by ring
  have signDiv (x : ℝ) : x / ((M 0 1)^2-M 0 0*M 1 1) =
      -(x / (M 0 0*M 1 1-(M 0 1)^2)) := by
    rw [negden,div_neg]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,neg_div]
  all_goals simp only [signDiv,neg_neg]

theorem actual_local_schur_is_scalar_projection (M : Matrix (Fin 4) (Fin 4) ℝ) (sym : Mᵀ=M)
    (pos : (localTangentBlock M).det≠0) (i j : Fin 2) :
    hingeNormalSchur (localTangentBlock M) (localUpperBlock M) (localLowerBlock M) (localRayBlock M) i j =
      localHingeScalarProjection M i j := by
  unfold hingeNormalSchur
  rw [local_tangent_inverse_scalar M sym pos]
  simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,localRayBlock,localLowerBlock,
    localUpperBlock,Matrix.submatrix_apply]
  let q := (localTangentBlock M).det
  change M (rayMark i) (rayMark j) -
    ((M (rayMark i) 0 * (M 1 1 / q) + M (rayMark i) 1 * (-M 0 1 / q)) * M 0 (rayMark j) +
     (M (rayMark i) 0 * (-M 0 1 / q) + M (rayMark i) 1 * (M 0 0 / q)) * M 1 (rayMark j)) = _
  dsimp only [q]
  rw [local_tangent_det_scalar M sym]
  unfold localHingeScalarProjection
  ring

theorem local_split_gram_blocks (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.submatrix (finSumFinEquiv : Fin 2⊕Fin 2≃Fin 4) finSumFinEquiv =
      fromBlocks (localTangentBlock M) (localUpperBlock M) (localLowerBlock M) (localRayBlock M) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem actual_local_conormal_block_of_marked_gram (M : Matrix (Fin 4) (Fin 4) ℝ)
    {u v g : ℝ} (_sym : Mᵀ=M) (pos : 0<(localTangentBlock M).det)
    (hΔ : 0<g^2-u*v)
    (hs : hingeNormalSchur (localTangentBlock M) (localUpperBlock M)
      (localLowerBlock M) (localRayBlock M)=!![u,g;g,v]) :
    M⁻¹ (rayMark 0) (rayMark 0)=-(v/(g^2-u*v)) ∧
    M⁻¹ (rayMark 1) (rayMark 1)=-(u/(g^2-u*v)) ∧
    M⁻¹ (rayMark 0) (rayMark 1)=g/(g^2-u*v) ∧
    -M.det=(localTangentBlock M).det*(g^2-u*v) := by
  let e : Fin 2⊕Fin 2≃Fin 4 := finSumFinEquiv
  have d2 : (hingeNormalSchur (localTangentBlock M) (localUpperBlock M)
      (localLowerBlock M) (localRayBlock M)).det=u*v-g*g := by
    rw [hs]
    norm_num [Matrix.det_fin_two]
  have d2ne : (hingeNormalSchur (localTangentBlock M) (localUpperBlock M)
      (localLowerBlock M) (localRayBlock M)).det≠0 := by rw [d2]; nlinarith
  have inv (i j : Fin 2) :
      M⁻¹ (rayMark i) (rayMark j) =
      ( !![-v/(g^2-u*v),g/(g^2-u*v);g/(g^2-u*v),-u/(g^2-u*v)] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    have J := actual_hinge_dual_normal_block (localTangentBlock M) (localUpperBlock M)
      (localLowerBlock M) (localRayBlock M) pos.ne' d2ne i j
    rw [←local_split_gram_blocks,Matrix.inv_submatrix_equiv,hs,actual_ray_gram_inverse _ _ _ hΔ.ne'] at J
    exact J
  have mdet := actual_hinge_block_determinant (localTangentBlock M) (localUpperBlock M)
      (localLowerBlock M) (localRayBlock M) pos.ne'
  rw [←local_split_gram_blocks,det_submatrix_equiv_self,d2] at mdet
  refine ⟨?_,?_,inv 0 1,?_⟩
  · have v0 : M⁻¹ (rayMark 0) (rayMark 0) = -v/(g^2-u*v) := inv 0 0
    simpa only [neg_div] using v0
  · have u0 : M⁻¹ (rayMark 1) (rayMark 1) = -u/(g^2-u*v) := inv 1 1
    simpa only [neg_div] using u0
  · rw [mdet]
    ring

#print axioms actual_local_schur_is_scalar_projection
#print axioms actual_local_conormal_block_of_marked_gram
end
end SAQG.Causal.FacetTransport
