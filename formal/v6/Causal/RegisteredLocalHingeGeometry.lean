import Causal.RegisteredCellSchlafli
import Causal.LocalHingeSchurGeometry

/-! Local measurable Schläfli data directly from the registered hinge
frame of the actual edge table. The alternate choice of apex is a
unimodular re-marking of the same cell, not an independent simplex. -/
namespace SAQG.Causal.FacetTransport
open Matrix
open scoped Matrix Topology BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def registeredHingeGram (d : NorthLengthVariation) (h : AllRegisteredHinge) (c : Bool×Fin 3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  markedEdgeGram (fun i j => referenceVaried d (registeredHingeFrame h c i) (registeredHingeFrame h c j))

def registeredLocalTangentDet (d : NorthLengthVariation) (h : AllRegisteredHinge) (c : Bool×Fin 3) : ℝ :=
  (localTangentBlock (registeredHingeGram d h c)).det

def registeredLocalProjected (d : NorthLengthVariation) (h : AllRegisteredHinge) (c : Bool×Fin 3)
    (i j : Fin 2) : ℝ :=
  localHingeScalarProjection (registeredHingeGram d h c) i j

def localFrameGramOf (sq : TentVertex→TentVertex→ℝ) (f : Fin 5→TentVertex) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  markedEdgeGram (fun i j => sq (f i) (f j))

theorem registered_local_hinge_projection_is_cone (d : NorthLengthVariation) (h : AllRegisteredHinge)
    (c : Bool×Fin 3) (i j : Fin 2) :
    registeredLocalProjected d h c i j =
      let f := registeredHingeFrame h c
      coneProjection (apexGram (referenceVaried d) (f 0)) (f 1) (f 2)
        (f (rayMark i).succ) (f (rayMark j).succ) := rfl

theorem registered_local_hinge_gram_is_symmetric (d : NorthLengthVariation) (h : AllRegisteredHinge)
    (c : Bool×Fin 3) : (registeredHingeGram d h c)ᵀ=registeredHingeGram d h c :=
  marked_gram_is_symmetric _ (fun _ _ => referenceLength_symm _ _ _)

theorem registered_local_hinge_determinant_matches (d : NorthLengthVariation) (h : AllRegisteredHinge)
    (c : Bool×Fin 3) :
    let f := registeredHingeFrame h c
    4*registeredLocalTangentDet d h c =
      triangleDiscriminant (referenceVaried d (f 0) (f 1)) (referenceVaried d (f 0) (f 2))
        (referenceVaried d (f 1) (f 2)) := by
  rw [registeredLocalTangentDet,local_tangent_det_scalar _ (registered_local_hinge_gram_is_symmetric d h c)]
  dsimp [registeredHingeGram,markedEdgeGram,triangleDiscriminant]
  rw [referenceLength_diag,referenceLength_diag]
  ring

theorem registered_local_hinge_area_is_geometric (d : NorthLengthVariation) (h : AllRegisteredHinge)
    (c : Bool×Fin 3) (_p : 0≤registeredLocalTangentDet d h c) :
    √(registeredLocalTangentDet d h c)/2 = allRegisteredArea d h := by
  have A : allRegisteredArea d h=√(4*registeredLocalTangentDet d h c)/4 := by
    rw [registered_local_hinge_determinant_matches]
    cases h <;> rename_i h <;> cases h <;> rfl
  rw [A,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  norm_num
  ring

theorem registered_closed_local_projection_is_actual (d : NorthLengthVariation) (B : ClosedBranchAt d)
    (h : ClosedHingeIndex) (c : Bool×Fin 3) (i j : Fin 2) :
    registeredLocalProjected d (.inl h) c i j =
      let r : Fin 2→Link := match h with
        | .inl _ => ![polarIn c.2,polarOut c.2]
        | .inr k => ![otherEquator k (decide (c.2=k+1)),starPole (!c.1)]
      registeredStarGram d (closedLink h) (r i) (r j) := by
  cases h with
  | inl b =>
    rw [registered_local_hinge_projection_is_cone]
    fin_cases i <;> fin_cases j <;> exact
      (two_hinge_projections_agree d (starPole b) _ _ B.1.1.ne' (B.2 b).1.ne').symm
  | inr k =>
    rw [registered_local_hinge_projection_is_cone]
    fin_cases i <;> fin_cases j <;> exact
      (two_hinge_projections_agree d (northEquator k) _ _ B.1.1.ne' (B.1.2 k).1.ne').symm

theorem registered_open_local_projection_is_actual (d : NorthLengthVariation)
    (h : RegisteredOpenHinge) (c : Bool×Fin 3) (i j : Fin 2) :
    registeredLocalProjected d (.inr h) c i j =
      let r : Fin 2→TentVertex := ![h.ray0,h.ray1 c]
      registeredExteriorGram d h (r i) (r j) := by
  rw [registered_local_hinge_projection_is_cone]
  fin_cases i <;> fin_cases j <;> rfl

theorem registered_local_angle_is_actual (d : NorthLengthVariation) (B : ClosedBranchAt d)
    (h : AllRegisteredHinge) (c : Bool×Fin 3) :
    canonicalGramTurn (registeredLocalProjected d h c 0 0)
      (registeredLocalProjected d h c 1 1) (registeredLocalProjected d h c 0 1) =
    allRegisteredAngle d h c := by
  cases h with
  | inl i =>
    rw [registered_closed_local_projection_is_actual d B,
      registered_closed_local_projection_is_actual d B,registered_closed_local_projection_is_actual d B]
    cases i <;> rfl
  | inr e => rw [registered_open_local_projection_is_actual,
      registered_open_local_projection_is_actual,registered_open_local_projection_is_actual]; rfl

theorem registered_local_frame_is_reread_of_cell (d : NorthLengthVariation) (s : Bool×Fin 3)
    (h : AllRegisteredHinge) (π : Equiv.Perm (Fin 5))
    (E : ∀ i, registeredHingeFrame h s i=registeredCellFrame s (π i)) :
    registeredHingeGram d h s =
      (affineRebase π)ᵀ*registeredCellEdgeGram d s*affineRebase π := by
  have F : (fun i j => referenceVaried d (registeredHingeFrame h s i) (registeredHingeFrame h s j)) =
      fun i j => referenceVaried d (registeredCellFrame s (π i)) (registeredCellFrame s (π j)) := by
    funext i j
    rw [E,E]
  unfold registeredHingeGram
  rw [F]
  let sq : Fin 5→Fin 5→ℝ := fun i j => referenceVaried d (registeredCellFrame s i) (registeredCellFrame s j)
  change markedEdgeGram (fun i j => sq (π i) (π j)) =
    (affineRebase π)ᵀ*markedEdgeGram sq*affineRebase π
  exact marked_gram_rebase sq (fun i j => referenceLength_symm d (registeredCellFrame s i) (registeredCellFrame s j))
    (fun i => referenceLength_diag d (registeredCellFrame s i)) π

theorem registered_hinge_conormal_pair_is_actual (d : NorthLengthVariation) (s : Bool×Fin 3)
    (h : AllRegisteredHinge) (π : Equiv.Perm (Fin 5))
    (E : ∀ i, registeredHingeFrame h s i=registeredCellFrame s (π i))
    (p : 0<registeredLocalTangentDet d h s)
    (n : 0<(registeredLocalProjected d h s 0 1)^2-
      registeredLocalProjected d h s 0 0*registeredLocalProjected d h s 1 1) :
    let G := registeredCellEdgeGram d s
    let u := registeredLocalProjected d h s 0 0
    let v := registeredLocalProjected d h s 1 1
    let g := registeredLocalProjected d h s 0 1
    let Δ := g^2-u*v
    barycentricConormalGram G (π 3) (π 3)=-(v/Δ) ∧
    barycentricConormalGram G (π 4) (π 4)=-(u/Δ) ∧
    barycentricConormalGram G (π 3) (π 4)=g/Δ ∧
    -G.det=registeredLocalTangentDet d h s*Δ := by
  let L := registeredHingeGram d h s
  have HL := registered_local_frame_is_reread_of_cell d s h π E
  have sym := registered_local_hinge_gram_is_symmetric d h s
  have Area (i j : Fin 2) := actual_local_schur_is_scalar_projection L sym p.ne' i j
  -- The only symmetry used is of this actual symmetric Gram matrix.
  have Hs : (hingeNormalSchur (localTangentBlock L) (localUpperBlock L)
        (localLowerBlock L) (localRayBlock L))ᵀ=
      hingeNormalSchur (localTangentBlock L) (localUpperBlock L) (localLowerBlock L) (localRayBlock L) := by
    have d' : (localRayBlock L)ᵀ=localRayBlock L := by
      ext i j
      exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M (rayMark i) (rayMark j)) sym
    have a' : (localTangentBlock L)ᵀ=localTangentBlock L := by
      ext i j
      exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M (tangentMark i) (tangentMark j)) sym
    have cb : (localLowerBlock L)ᵀ=localUpperBlock L := by
      ext i j
      exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M (tangentMark i) (rayMark j)) sym
    have bc : (localUpperBlock L)ᵀ=localLowerBlock L := by
      ext i j
      exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M (rayMark i) (tangentMark j)) sym
    unfold hingeNormalSchur
    simp only [transpose_sub,transpose_mul,transpose_nonsing_inv,d',a',cb,bc,Matrix.mul_assoc]
  have cross := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) Hs
  have S : hingeNormalSchur (localTangentBlock L) (localUpperBlock L)
      (localLowerBlock L) (localRayBlock L) =
        !![registeredLocalProjected d h s 0 0,registeredLocalProjected d h s 0 1;
           registeredLocalProjected d h s 0 1,registeredLocalProjected d h s 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact Area 0 0
    · exact Area 0 1
    · exact cross.trans (Area 0 1)
    · exact Area 1 1
  have H := actual_local_conormal_block_of_marked_gram L sym p n S
  have R (i j : Fin 5) : barycentricConormalGram L i j =
      barycentricConormalGram (registeredCellEdgeGram d s) (π i) (π j) := by
    change barycentricConormalGram (registeredHingeGram d h s) i j=_
    rw [HL]
    exact barycentric_conormal_pair_rebase _ _ _ _
  have K (i j : Fin 4) : barycentricConormalGram L i.succ j.succ = L⁻¹ i j := by
    simp only [barycentricConormalGram,barycentricCovector,Fin.cases_succ]
    simp [ite_mul,mul_ite,Finset.sum_ite_eq']
  have K₀ : barycentricConormalGram (registeredCellEdgeGram d s) (π 3) (π 3) =
      L⁻¹ (rayMark 0) (rayMark 0) := (R 3 3).symm.trans (K (rayMark 0) (rayMark 0))
  have K₁ : barycentricConormalGram (registeredCellEdgeGram d s) (π 4) (π 4) =
      L⁻¹ (rayMark 1) (rayMark 1) := (R 4 4).symm.trans (K (rayMark 1) (rayMark 1))
  have K₀₁ : barycentricConormalGram (registeredCellEdgeGram d s) (π 3) (π 4) =
      L⁻¹ (rayMark 0) (rayMark 1) := (R 3 4).symm.trans (K (rayMark 0) (rayMark 1))
  have D : L.det=(registeredCellEdgeGram d s).det := by
    change (registeredHingeGram d h s).det=_
    rw [HL,affine_rebased_gram_determinant]
  exact ⟨K₀.trans H.1,K₁.trans H.2.1,K₀₁.trans H.2.2.1,(congrArg Neg.neg D).symm.trans H.2.2.2⟩

#print axioms registered_local_angle_is_actual
#print axioms registered_hinge_conormal_pair_is_actual
end
end SAQG.Causal.FacetTransport
