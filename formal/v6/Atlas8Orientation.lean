import S08History

/-! §8. Native orientation from the literal mesh. Two successive
crossings occupy different boundary tetrahedra in the same 4-cell.
Otherwise the incidence bijection would identify both directed
occurrences. A tetrahedron has a unique omitted vertex for the common
physical triangle, so its computed crossing side would coincide at
both ends. The entry and exit bits of a given side are opposite. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 760
variable {Q T E H : ℕ→Type} {P : PhysicalNormalPlane}

private def triSlot : TriangleLabel → Option (Fin 2) → FacetLabel
  | none,none => some 0
  | none,some j => some ((0:Fin 3).succAbove j)
  | some _,none => none
  | some i,some j => some (i.succAbove j)

private theorem triSlot_vertex (F : SpacelikeAffineFacet) (i : TriangleLabel) (j : Option (Fin 2)) :
    (F.triangleProperParam i).vertex j=F.toProperParam.vertex (triSlot i j) := by
  cases i with
  | none =>
    change (F.capProperParam 0).vertex j=_
    rw [F.capProper_vertex]
    cases j <;> rfl
  | some i =>
    cases j with
    | none => simp [SpacelikeAffineFacet.triangleProperParam,SpacelikeAffineFacet.lowerProperParam,
        SpacelikeAffineFacet.toProperParam,ProperParam.vertex,ProperParam.embed,simplexRefVertex,triSlot]
    | some j =>
      change F.embed (i.insertNth 0 (refAxis j))=F.embed (refAxis (i.succAbove j))
      rw [insertZero_refAxis]

private theorem tetrahedron_vertex_injective (F : SpacelikeAffineFacet) :
    Function.Injective F.toProperParam.vertex := by
  intro i j he
  change F.base+F.tangent (simplexRefVertex i)=F.base+F.tangent (simplexRefVertex j) at he
  have e : simplexRefVertex i=simplexRefVertex j := by
    by_contra neq
    have nz : simplexRefVertex i-simplexRefVertex j≠0 := sub_ne_zero.mpr neq
    have hp : 0<flatPair (F.tangent (simplexRefVertex i-simplexRefVertex j))
      (F.tangent (simplexRefVertex i-simplexRefVertex j)) := F.spacelike _ nz
    rw [map_sub,add_left_cancel he,sub_self,map_zero] at hp
    simp at hp
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      have hh := congrFun e j
      simp [simplexRefVertex,refAxis] at hh
  | some i =>
    cases j with
    | none =>
      have hh := congrFun e i
      simp [simplexRefVertex,refAxis] at hh
    | some j =>
      by_contra neq
      have ne : i≠j := fun eq=>neq (congrArg some eq)
      have hh := congrFun e i
      simp [simplexRefVertex,refAxis,ne.symm] at hh

theorem same_facet_same_registered_hinge_side (X Y : PlaneIncidence P) (eq : X.A=Y.A) :
    X.side=Y.side := by
  have unique : ∀ i j : TriangleLabel,(∀ a : Option (Fin 2),∃ b : Option (Fin 2),
      triSlot i a=triSlot j b)→i=j := by decide
  have ij : X.i=Y.i := by
    apply unique
    intro a
    let b := Y.perm.symm (X.perm a)
    refine ⟨b,tetrahedron_vertex_injective Y.A.facet ?_⟩
    have hx := X.vertices a
    rw [triSlot_vertex,eq] at hx
    have hy := Y.vertices (Y.perm.symm (X.perm a))
    rw [triSlot_vertex,Equiv.apply_symm_apply] at hy
    exact hx.trans hy.symm
  unfold PlaneIncidence.side PlaneIncidence.conormal
  rw [eq,ij]

theorem native_signed_mesh (R : PhysicalFiniteRefinement Q T E H) : NativeSignedMesh R := by
  intro n h i X
  let D := R.registry n
  let M := R.face n
  let j := finRotate _ i
  let u := X i
  let v := X j
  let e := ((D.walk h)[i.val]).1
  let f := ((D.walk h)[j.val]).1
  let b : Bool := match u.side with | .left => true | .right => false
  let c : Bool := match v.side with | .left => false | .right => true
  let p := M.occurrence (.inl (e,b))
  let q := M.occurrence (.inl (f,c))
  have ux : u.A=D.A e := (D.indexedIncidence_facet_label h i).1
  have vy : v.A=D.A f := (D.indexedIncidence_facet_label h j).1
  have ex : u.after=(R.cell n p.1).S := by
    unfold PlaneIncidence.after
    cases hs : u.side
    · change u.A.past=(R.cell n (M.occurrence (.inl (e,b))).1).S
      rw [ux,show b=false by simp only [b,hs]]
      exact (M.interior e).past_cell.symm
    · change u.A.future=(R.cell n (M.occurrence (.inl (e,b))).1).S
      rw [ux,show b=true by simp only [b,hs]]
      exact (M.interior e).future_cell.symm
  have ey : v.before=(R.cell n q.1).S := by
    unfold PlaneIncidence.before
    cases hs : v.side
    · change v.A.future=(R.cell n (M.occurrence (.inl (f,c))).1).S
      rw [vy,show c=true by simp only [c,hs]]
      exact (M.interior f).future_cell.symm
    · change v.A.past=(R.cell n (M.occurrence (.inl (f,c))).1).S
      rw [vy,show c=false by simp only [c,hs]]
      exact (M.interior f).past_cell.symm
  have same : p.1=q.1 := original_physical_cell_injective R n
    (ex.symm.trans ((D.indexedIncidence_matches h i).trans ey))
  have different : p.2≠q.2 := by
    intro equal
    have pq : p=q := Prod.ext same equal
    have bits : (e,b)=(f,c) := Sum.inl.inj (M.occurrence.injective pq)
    have ef : e=f := (Prod.mk.inj bits).1
    have bc : b=c := (Prod.mk.inj bits).2
    have sides := same_facet_same_registered_hinge_side u v (ux.trans ((congrArg D.A ef).trans vy.symm))
    unfold b c at bc
    rw [sides] at bc
    cases he : v.side <;> simp [he] at bc
  let σ := if b then (M.interior e).future_perm else (M.interior e).past_perm
  let τ := if c then (M.interior f).future_perm else (M.interior f).past_perm
  have mX (k : FacetLabel) :
      ((R.cell n p.1).S.boundaryProperParam p.2).vertex k=u.A.facet.toProperParam.vertex (σ k) := by
    rw [ux]
    unfold p σ
    cases b
    · exact (M.interior e).past_vertices k
    · exact (M.interior e).future_vertices k
  have mY (k : FacetLabel) :
      ((R.cell n p.1).S.boundaryProperParam q.2).vertex k=v.A.facet.toProperParam.vertex (τ k) := by
    rw [same,vy]
    unfold q τ
    cases c
    · exact (M.interior f).past_vertices k
    · exact (M.interior f).future_vertices k
  exact actual_same_simplex_distinct_facet_wedge_nonzero u v (R.cell n p.1) p.2 q.2 different σ τ mX mY

#print axioms same_facet_same_registered_hinge_side
#print axioms native_signed_mesh
end
end SAQG.Sections.Gravity.ReggeInterpolation
