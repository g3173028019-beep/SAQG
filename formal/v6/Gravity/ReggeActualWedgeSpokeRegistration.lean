import Gravity.ReggeActualRayCellSpoke
import Gravity.ReggeNormalizedCellLorentzMargin
import Gravity.ReggeWedgeDeterminantMargins
import Gravity.ReggeRegisteredGeodesicArea

/-! Recover the actual five-cell vertex permutation from the two
physical rays and the three registered hinge vertices. Strict oriented
normal area rules out repeated raw columns, so distinct facet labels
are not supplied as an extra conclusion-shaped input. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000

def AffineCell.normalizedLabelSpokes (S : AffineCell) (p : Vtx→Vtx) (a : ℝ) : Fin 4→Coord :=
  fun i => a⁻¹ • (S.vertex (p (some i))-S.vertex (p none))

theorem AffineCell.normalizedLabelSpokes_injective (S : AffineCell) (p : Vtx→Vtx) (a : ℝ)
    (hn : (wedgeCoordinateFrame (S.normalizedLabelSpokes p a)).det≠0) :
    Function.Injective p := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      exfalso
      apply hn
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro k
      change (a⁻¹ • (S.vertex (p (some j))-S.vertex (p none))) k=0
      simp only [hij,sub_self,smul_zero,Pi.zero_apply]
  | some i =>
    cases j with
    | none =>
      exfalso
      apply hn
      apply Matrix.det_eq_zero_of_column_eq_zero i
      intro k
      change (a⁻¹ • (S.vertex (p (some i))-S.vertex (p none))) k=0
      simp only [hij,sub_self,smul_zero,Pi.zero_apply]
    | some j =>
      congr 1
      by_contra hn'
      apply hn
      apply Matrix.det_zero_of_column_eq hn'
      intro k
      change (a⁻¹ • (S.vertex (p (some i))-S.vertex (p none))) k=
        (a⁻¹ • (S.vertex (p (some j))-S.vertex (p none))) k
      rw [hij]

theorem AffineCell.normalizedLabelSpokes_eq_rebase (S : AffineCell)
    (σ : Equiv.Perm Vtx) (a : ℝ) :
    S.normalizedLabelSpokes σ.symm a=S.normalizedRebasedSpokes σ a := by
  funext j
  unfold AffineCell.normalizedLabelSpokes AffineCell.normalizedRebasedSpokes
  congr 1
  rw [S.rebase_physicalLinear]
  change S.vertex (σ.symm (some j))-S.vertex (σ.symm none)=S.physicalLinear (rebaseLinear σ (refAxis j))
  have h : refAxis j=refVertex (some j)-refVertex none := by
    change axis j=axis j-0
    rw [sub_zero]
  rw [h,rebase_vertex_diff]
  exact S.side_vector (σ.symm none) (σ.symm (some j))

theorem PhysicalNormalPlane.normalized_wedge_frame_lorentz_det_ne
    (P : PhysicalNormalPlane) (a : ℝ) (ha : a≠0) (u v : NVec ℝ)
    (ht : P.triangle.gram.det≠0) (hv : SignedGramAngle.orientedArea u v≠0) :
    (wedgeGramInFrame backgroundGram (normalizedWedgeFrame P a u v)).det≠0 := by
  let w := normalizedWedgeFrame P a u v
  let M : WedgeGram := fun i j => flatPair (w i) (w j)
  have hM : ∀ i j,M i j=M j i := fun i j => flatPair_comm _ _
  have h₀ : w 0=a⁻¹ • P.triangle.tangent (refAxis 0) := rfl
  have h₁ : w 1=a⁻¹ • P.triangle.tangent (refAxis 1) := rfl
  have h₂ : w 2=P.physical u := rfl
  have h₃ : w 3=P.physical v := rfl
  have hflat (t : ℝ) (x y : Coord) :
      flatPair (t • x) (t • y)=t^2*flatPair x y := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  have hT : wedgeTangentDet M=(a⁻¹)^4*P.triangle.gram.det := by
    rw [Matrix.det_fin_two]
    simp only [wedgeTangentDet,M,h₀,h₁,hflat,P.triangle.gram_apply,←flatPair_apply]
    rw [flatPair_comm (P.triangle.tangent (refAxis 1)) (P.triangle.tangent (refAxis 0))]
    ring
  have ht' : wedgeTangentDet M≠0 := by rw [hT]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha)) ht
  have hp : wedgeNormalPacket M=(eta u u,eta v v,eta u v) := by
    simp only [wedgeNormalPacket,wedgeSchur,wedgeScalarSchur,M,h₀,h₁,h₂,h₃,map_smul,
      LinearMap.smul_apply,smul_eq_mul,P.pair_triangle_zero,P.physical_pair,mul_zero,
      sub_zero,add_zero,zero_div]
  have H := wedge_discriminant_full_det M hM ht'
  rw [hp] at H
  have hΔ : wedgeGramDiscriminant (eta u u) (eta v v) (eta u v)≠0 := by
    change SignedGramAngle.gramDiscriminant (eta u u) (eta v v) (eta u v)≠0
    rw [←SignedGramAngle.area_discriminant]
    exact pow_ne_zero _ hv
  have hGram : Matrix.of M=wedgeGramInFrame backgroundGram w := by
    ext i j
    exact (wedgeGramInFrame_background_entry w i j).symm
  intro hz
  rw [hGram,hz,neg_zero] at H
  exact (mul_ne_zero ht' hΔ) H

/-- The two actual neighboring interfaces of the same registered cell
supply the four normalized spokes in a genuine rebase of that cell.
No assumption that a chosen vertex table is injective is supplied. -/
theorem actual_wedge_spoke_rebase {P : PhysicalNormalPlane} (X Y : PlaneIncidence P)
    (a : ℝ) (ha : a≠0) (sameCell : X.after=Y.before)
    (ht : P.triangle.gram.det≠0) (hv : SignedGramAngle.orientedArea X.ray Y.ray≠0) :
    ∃ (σ : Equiv.Perm Vtx) (a₀ a₁ b₀ b₁ : ℝ),
    let S := X.after
    let U := S.normalizedRebasedSpokes σ a
    let W := normalizedWedgeFrame P a X.ray Y.ray
    W 0=U 0 ∧ W 1=U 1 ∧
    W 2=X.signedNormalizedRayCoefficient a • U 2+a₀ • U 0+a₁ • U 1 ∧
    W 3=Y.signedNormalizedRayCoefficient a • U 3+b₀ • U 0+b₁ • U 1 := by
  let S := X.after
  let W := normalizedWedgeFrame P a X.ray Y.ray
  obtain ⟨j₀,h₀⟩ := X.triangleVertex_in_after none
  obtain ⟨j₁,h₁⟩ := X.triangleVertex_in_after (some 0)
  obtain ⟨j₂,h₂⟩ := X.triangleVertex_in_after (some 1)
  have hSX : S=X.A.future ∨ S=X.A.past := by
    unfold S PlaneIncidence.after
    cases X.side <;> simp
  have hSY : S=Y.A.future ∨ S=Y.A.past := by
    change X.after=Y.A.future ∨ X.after=Y.A.past
    rw [sameCell]
    unfold PlaneIncidence.before
    cases Y.side <;> simp
  obtain ⟨j₃,a₀,a₁,hx⟩ := X.physical_normalizedRay_from_cell_spoke S hSX a ha
  obtain ⟨j₄,b₀,b₁,hy⟩ := Y.physical_normalizedRay_from_cell_spoke S hSY a ha
  let label : Vtx→Vtx := fun l => l.elim j₀ (![j₁,j₂,j₃,j₄])
  let U := S.normalizedLabelSpokes label a
  have hW₀ : W 0=U 0 := by
    change a⁻¹ • P.triangle.tangent (refAxis 0)=a⁻¹ • (S.vertex j₁-S.vertex j₀)
    rw [←P.triangle.vertex_spoke,h₀,h₁]
  have hW₁ : W 1=U 1 := by
    change a⁻¹ • P.triangle.tangent (refAxis 1)=a⁻¹ • (S.vertex j₂-S.vertex j₀)
    rw [←P.triangle.vertex_spoke,h₀,h₂]
  have hW₂ : W 2=X.signedNormalizedRayCoefficient a • U 2+a₀ • U 0+a₁ • U 1 := by
    rw [←hW₀,←hW₁]
    change P.physical X.ray=X.signedNormalizedRayCoefficient a • (a⁻¹ • (S.vertex j₃-S.vertex j₀))+
      a₀ • (a⁻¹ • P.triangle.tangent (refAxis 0))+a₁ • (a⁻¹ • P.triangle.tangent (refAxis 1))
    rw [←h₀]
    exact hx
  have hW₃ : W 3=Y.signedNormalizedRayCoefficient a • U 3+b₀ • U 0+b₁ • U 1 := by
    rw [←hW₀,←hW₁]
    change P.physical Y.ray=Y.signedNormalizedRayCoefficient a • (a⁻¹ • (S.vertex j₄-S.vertex j₀))+
      b₀ • (a⁻¹ • P.triangle.tangent (refAxis 0))+b₁ • (a⁻¹ • P.triangle.tangent (refAxis 1))
    rw [←h₀]
    exact hy
  have hU : (wedgeCoordinateFrame U).det≠0 := by
    intro hz
    have he := wedgeGramInFrame_det_spoke_change backgroundGram U W (X.signedNormalizedRayCoefficient a)
      (Y.signedNormalizedRayCoefficient a) a₀ a₁ b₀ b₁ hW₀ hW₁ hW₂ hW₃
    rw [wedgeGramInFrame_det backgroundGram U,hz,zero_pow (by norm_num : (2:ℕ)≠0),
      zero_mul,mul_zero] at he
    exact P.normalized_wedge_frame_lorentz_det_ne a ha X.ray Y.ray ht hv he
  let π := Equiv.ofBijective label ⟨S.normalizedLabelSpokes_injective label a hU,
    Finite.surjective_of_injective (S.normalizedLabelSpokes_injective label a hU)⟩
  refine ⟨π.symm,a₀,a₁,b₀,b₁,?_⟩
  have e : U=S.normalizedRebasedSpokes π.symm a := S.normalizedLabelSpokes_eq_rebase π.symm a
  dsimp only
  rw [←e]
  exact ⟨hW₀,hW₁,hW₂,hW₃⟩

#print axioms AffineCell.normalizedLabelSpokes_injective
#print axioms AffineCell.normalizedLabelSpokes_eq_rebase
#print axioms PhysicalNormalPlane.normalized_wedge_frame_lorentz_det_ne
#print axioms actual_wedge_spoke_rebase
end
end SAQG.Sections.Gravity.ReggeInterpolation
