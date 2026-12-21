import Causal.BarycentricSchlafli
import Mathlib.GroupTheory.OrderOfElement

/-! Re-marking an actual affine 4-simplex, including moving its apex.
Vertex permutations change the edge basis with a unimodular linear map.
The barycentric conormal pair is independent of that marking. -/
namespace SAQG.Causal.FacetTransport
open Matrix
open scoped Matrix BigOperators
noncomputable section

def affineStdVertex : Fin 5→(Fin 4→ℝ) :=
  Fin.cases 0 (fun i => Pi.single i 1)

def affineRebase (π : Equiv.Perm (Fin 5)) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a j => affineStdVertex (π j.succ) a-affineStdVertex (π 0) a

theorem affine_rebase_column (π : Equiv.Perm (Fin 5)) (j : Fin 4) :
    (affineRebase π).col j = affineStdVertex (π j.succ)-affineStdVertex (π 0) := rfl

theorem affine_rebase_mul_vertex (π : Equiv.Perm (Fin 5)) (i : Fin 5) :
    affineRebase π *ᵥ affineStdVertex i = affineStdVertex (π i)-affineStdVertex (π 0) := by
  cases i using Fin.cases with
  | zero => simp [affineStdVertex]
  | succ i =>
      change affineRebase π *ᵥ Pi.single i 1 = _
      rw [Matrix.mulVec_single_one,affine_rebase_column]

theorem affine_rebase_one : affineRebase (1 : Equiv.Perm (Fin 5))=1 := by
  ext a j
  simp [affineRebase,affineStdVertex,Matrix.one_apply,Pi.single_apply]

theorem affine_rebase_mul (π ρ : Equiv.Perm (Fin 5)) :
    affineRebase (π*ρ)=affineRebase π*affineRebase ρ := by
  have H (j : Fin 4) :
      (affineRebase (π*ρ)).col j=(affineRebase π*affineRebase ρ).col j := by
    have E : (affineRebase π*affineRebase ρ).col j=
        affineRebase π *ᵥ (affineRebase ρ).col j := rfl
    rw [E,affine_rebase_column,affine_rebase_column,mulVec_sub,affine_rebase_mul_vertex,
      affine_rebase_mul_vertex]
    change affineStdVertex (π (ρ j.succ))-affineStdVertex (π (ρ 0)) = _
    abel
  ext a j
  exact congrFun (H j) a

def affineRebaseHom : Equiv.Perm (Fin 5) →* Matrix (Fin 4) (Fin 4) ℝ where
  toFun := affineRebase
  map_one' := affine_rebase_one
  map_mul' := affine_rebase_mul

theorem affine_rebase_det_square (π : Equiv.Perm (Fin 5)) :
    (affineRebase π).det^2=1 := by
  let n := orderOf π
  have hn : n≠0 := (orderOf_pos π).ne'
  have e : (affineRebase π).det^n=1 := by
    change (affineRebaseHom π).det ^ orderOf π = 1
    rw [← Matrix.det_pow,← map_pow,pow_orderOf_eq_one,map_one,Matrix.det_one]
  have E : |(affineRebase π).det|^n=(1:ℝ)^n := by rw [← abs_pow,e,abs_one,one_pow]
  have h : |(affineRebase π).det|=1 := by
    refine (pow_left_strictMonoOn₀ (M₀:=ℝ) hn).injOn ?_ ?_ E
    · change 0 ≤ |(affineRebase π).det|
      exact abs_nonneg _
    · change (0:ℝ) ≤ 1
      norm_num
  rw [← sq_abs,h,one_pow]

theorem barycentric_evaluation_at_vertex (i j : Fin 5) :
    (∑ k : Fin 4, barycentricCovector i k*affineStdVertex j k) =
      (if i=j then (1:ℝ) else 0)-(if i=0 then 1 else 0) := by
  cases i using Fin.cases with
  | zero =>
      cases j using Fin.cases <;> simp [barycentricCovector,affineStdVertex,Pi.single_apply,eq_comm]
  | succ i =>
      cases j using Fin.cases <;> simp [barycentricCovector,affineStdVertex,Pi.single_apply,eq_comm]

def barycentricCoefficientMatrix : Matrix (Fin 5) (Fin 4) ℝ := Matrix.of barycentricCovector

theorem barycentric_rebase_covectors (π : Equiv.Perm (Fin 5)) :
    (barycentricCoefficientMatrix.submatrix π id)*affineRebase π =
      barycentricCoefficientMatrix := by
  ext i j
  change (∑ a : Fin 4, barycentricCovector (π i) a*
    (affineStdVertex (π j.succ) a-affineStdVertex (π 0) a))=barycentricCovector i j
  simp only [mul_sub,Finset.sum_sub_distrib,barycentric_evaluation_at_vertex,Equiv.apply_eq_iff_eq]
  cases i using Fin.cases with
  | zero => simp [barycentricCovector,(Fin.succ_ne_zero j).symm]; ring
  | succ i => simp [barycentricCovector,eq_comm]

theorem barycentric_matrix_form (G : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 5) :
    barycentricConormalGram G i j =
      (barycentricCoefficientMatrix*G⁻¹*barycentricCoefficientMatrixᵀ) i j := by
  change (∑ a : Fin 4, ∑ b : Fin 4, barycentricCovector i a*G⁻¹ a b*barycentricCovector j b) =
    ∑ b : Fin 4, (∑ a : Fin 4, barycentricCovector i a*G⁻¹ a b)*barycentricCovector j b
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

theorem barycentric_conormal_pair_rebase (π : Equiv.Perm (Fin 5))
    (G : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 5) :
    barycentricConormalGram ((affineRebase π)ᵀ*G*affineRebase π) i j =
      barycentricConormalGram G (π i) (π j) := by
  let T := affineRebase π
  let B := barycentricCoefficientMatrix
  have t1 : IsUnit T.det := isUnit_iff_ne_zero.2 (by
    intro e
    have h := affine_rebase_det_square π
    change T.det^2=1 at h
    simp [e] at h)
  have eBT : (B.submatrix π id)*T=B := barycentric_rebase_covectors π
  have eB : B*T⁻¹=B.submatrix π id := by
    calc
      _ = (B.submatrix π id)*T*T⁻¹ := congrArg (·*T⁻¹) eBT.symm
      _ = _ := mul_nonsing_inv_cancel_right T _ t1
  have eBt : (T⁻¹)ᵀ*Bᵀ=(B.submatrix π id)ᵀ := by
    rw [← transpose_mul,eB]
  rw [barycentric_matrix_form,barycentric_matrix_form]
  change (B*(Tᵀ*G*T)⁻¹*Bᵀ) i j=(B*G⁻¹*Bᵀ) (π i) (π j)
  have H : B*(Tᵀ*G*T)⁻¹*Bᵀ = (B*T⁻¹)*G⁻¹*((T⁻¹)ᵀ*Bᵀ) := by
    rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,← transpose_nonsing_inv]
    simp only [Matrix.mul_assoc]
  rw [H,eB,eBt]
  rfl

theorem affine_rebased_gram_determinant (π : Equiv.Perm (Fin 5))
    (G : Matrix (Fin 4) (Fin 4) ℝ) :
    ((affineRebase π)ᵀ*G*affineRebase π).det=G.det := by
  rw [det_mul,det_mul,det_transpose]
  calc
    _ = (affineRebase π).det^2*G.det := by ring
    _ = _ := by rw [affine_rebase_det_square,one_mul]

#print axioms affine_rebase_det_square
#print axioms barycentric_conormal_pair_rebase
#print axioms affine_rebased_gram_determinant
end
end SAQG.Causal.FacetTransport
