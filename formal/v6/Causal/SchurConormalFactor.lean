import Causal.BarycentricSchlafli
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Exact local geometry of a hinge pair. In the edge basis whose first
two coordinates span the hinge, the conormals to the two adjacent
tetrahedra are the last two *dual* coordinates. Their Gram is the
lower-right block of the inverse full simplex metric. -/
namespace SAQG.Causal.FacetTransport
open Matrix
open scoped Matrix
noncomputable section

def hingeNormalSchur (A B C D : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := D-C*A⁻¹*B

theorem actual_hinge_block_determinant (A B C D : Matrix (Fin 2) (Fin 2) ℝ) (ha : A.det≠0) :
    (fromBlocks A B C D).det=A.det*(hingeNormalSchur A B C D).det := by
  let : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.2 ha)
  simpa only [hingeNormalSchur,invOf_eq_nonsing_inv] using det_fromBlocks₁₁ A B C D

theorem actual_hinge_dual_normal_block (A B C D : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : A.det≠0) (hs : (hingeNormalSchur A B C D).det≠0) (i j : Fin 2) :
    (fromBlocks A B C D)⁻¹ (Sum.inr i) (Sum.inr j) =
      (hingeNormalSchur A B C D)⁻¹ i j := by
  let : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.2 ha)
  have H : IsUnit (D-C*⅟A*B).det := by
    simpa only [invOf_eq_nonsing_inv,hingeNormalSchur] using (isUnit_iff_ne_zero.2 hs)
  let : Invertible (D-C*⅟A*B) := invertibleOfIsUnitDet _ H
  let : Invertible (fromBlocks A B C D) := fromBlocks₁₁Invertible A B C D
  have H := invOf_fromBlocks₁₁_eq A B C D
  have E := congrArg (fun M : Matrix ((Fin 2)⊕(Fin 2)) ((Fin 2)⊕(Fin 2)) ℝ =>
    M (Sum.inr i) (Sum.inr j)) H
  simpa only [invOf_eq_nonsing_inv,fromBlocks_apply₂₂,hingeNormalSchur] using E

theorem actual_ray_gram_inverse (u v g : ℝ) (hΔ : g^2-u*v≠0) :
    ( !![u,g;g,v] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![-v/(g^2-u*v),g/(g^2-u*v);g/(g^2-u*v),-u/(g^2-u*v)] := by
  generalize h : g^2-u*v = z at hΔ ⊢
  apply inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  all_goals field_simp [hΔ]
  all_goals (rw [←h]; ring)

/-- The actual normalized dual normals therefore read the same g/√uv
in the canonical positive-determinant Lorentz normal chart. -/
theorem hinge_block_normalized_pair_is_geometric (A B C D : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : A.det≠0) (u v g : ℝ)
    (hs : hingeNormalSchur A B C D=!![u,g;g,v]) (hu : 0<u) (hv : 0<v)
    (hΔ : 0<g^2-u*v) :
    let Q := (fromBlocks A B C D)⁻¹
    Q (Sum.inr (0:Fin 2)) (Sum.inr (1:Fin 2)) /
      (√(-Q (Sum.inr (0:Fin 2)) (Sum.inr (0:Fin 2)))*
       √(-Q (Sum.inr (1:Fin 2)) (Sum.inr (1:Fin 2))))=normalizeGram u v g := by
  have H : (hingeNormalSchur A B C D).det≠0 := by
    rw [hs]
    norm_num [Matrix.det_fin_two]
    intro z
    apply hΔ.ne'
    rw [pow_two]
    exact (sub_eq_zero.mp z).symm |> sub_eq_zero.mpr
  have E := actual_hinge_dual_normal_block A B C D ha H
  dsimp only
  rw [E,E,E,hs,actual_ray_gram_inverse u v g hΔ.ne']
  simpa [neg_div] using inverse_normal_pairing u v g hu hv hΔ

theorem actual_hinge_block_volume_factor (A B C D : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : 0<A.det) (u v g : ℝ)
    (hs : hingeNormalSchur A B C D=!![u,g;g,v]) (hu : 0<u) (hv : 0<v)
    (hΔ : 0<g^2-u*v) :
    (√A.det/2)*(√u*√v/√(g^2-u*v)) =
      (√(-(fromBlocks A B C D).det)/2)*(√(v/(g^2-u*v))*√(u/(g^2-u*v))) := by
  have hsdet : (hingeNormalSchur A B C D).det = u*v-g*g := by
    rw [hs]
    norm_num [Matrix.det_fin_two]
  rw [actual_hinge_block_determinant A B C D ha.ne',hsdet,
    show -(A.det*(u*v-g*g))=A.det*(g^2-u*v) by ring]
  exact inverse_normal_pair_area_factor _ _ _ _ ha hu hv hΔ

#print axioms actual_hinge_dual_normal_block
#print axioms hinge_block_normalized_pair_is_geometric
#print axioms actual_hinge_block_volume_factor
end
end SAQG.Causal.FacetTransport
