import Gravity.ReggeMovedNormalProjection

/-! The moving hinge tangent plane and both interface rays are common
actual physical vertex data. The local projected Gram on each cell
therefore reads the same ambient pairing of the moved incident rays.
This supplies the geometric identification needed before a common
oriented Lorentz chart can telescope the nonlinear angles. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

theorem ProperParam.vertex_spoke {n : ℕ} (P : ProperParam n) (i : Fin n) :
    P.vertex (some i)-P.vertex none=P.tangent (refAxis i) := by
  unfold ProperParam.vertex ProperParam.embed
  simp only [simplexRefVertex,map_zero,add_zero]
  abel

theorem SpacelikeAffineFacet.triangleVertex_in_facet (F : SpacelikeAffineFacet)
    (i : TriangleLabel) (j : Option (Fin 2)) :
    ∃ k : Option (Fin 3),(F.triangleProperParam i).vertex j=F.embed (simplexRefVertex k) := by
  cases i with
  | none =>
    change ∃ k : Option (Fin 3),(F.capProperParam 0).vertex j=F.embed (simplexRefVertex k)
    cases j with
    | none =>
      refine ⟨some 0,?_⟩
      rw [ProperParam.vertex,F.capProper_embed]
      congr 1
      funext i
      fin_cases i <;> simp [simplexRefVertex,height,refAxis]
    | some j =>
      refine ⟨some ((0:Fin 3).succAbove j),?_⟩
      have hz : height (refAxis j)=0 := by simp [height,refAxis,Finset.sum_ite_eq]
      rw [ProperParam.vertex,F.capProper_embed,
        show simplexRefVertex (some j)=refAxis j from rfl,hz,insertZero_refAxis]
      rfl
  | some i =>
    change ∃ k : Option (Fin 3),(F.lowerProperParam i).vertex j=_
    cases j with
    | none =>
      refine ⟨none,?_⟩
      rw [ProperParam.vertex,F.lowerProper_embed]
      unfold SpacelikeAffineFacet.lowerTriangleParam
      congr 1
      funext x
      exact Fin.succAboveCases i (by simp [simplexRefVertex])
        (fun t => by simp [simplexRefVertex]) x
    | some j =>
      refine ⟨some (i.succAbove j),?_⟩
      rw [ProperParam.vertex,F.lowerProper_embed]
      unfold SpacelikeAffineFacet.lowerTriangleParam
      exact congrArg F.embed (insertZero_refAxis i j)

theorem PlaneIncidence.triangleVertex_in_after {P : PhysicalNormalPlane}
    (X : PlaneIncidence P) (j : Option (Fin 2)) :
    ∃ k : Vtx,P.triangle.vertex j=X.after.vertex k := by
  obtain ⟨k,hk⟩ := X.A.facet.triangleVertex_in_facet X.i (X.perm.symm j)
  have h := X.vertices (X.perm.symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [←h,hk]
  unfold PlaneIncidence.after
  cases X.side with
  | left => exact ⟨X.A.futureVertex k,X.A.future_geometry k⟩
  | right => exact ⟨X.A.pastVertex k,X.A.past_geometry k⟩

def ProperParam.movedTangentAxis {n : ℕ} (P : ProperParam n)
    (ξ : Coord→Coord) (t : ℝ) (j : Fin n) : Coord :=
  movedVertex ξ t (P.vertex (some j))-movedVertex ξ t (P.vertex none)

theorem PlaneIncidence.movedLinear_triangle_match {P : PhysicalNormalPlane}
    (X : PlaneIncidence P) (ξ : Coord→Coord) (t : ℝ) (j : Fin 2) :
    X.after.movedLinear ξ t (P.triangle.tangent (refAxis j))=P.triangle.movedTangentAxis ξ t j := by
  obtain ⟨k₀,h₀⟩ := X.triangleVertex_in_after none
  obtain ⟨k₁,h₁⟩ := X.triangleVertex_in_after (some j)
  unfold ProperParam.movedTangentAxis
  rw [←P.triangle.vertex_spoke j,h₀,h₁,X.after.movedLinear_edge X.after_size]

def PhysicalNormalPlane.movedRay {I : Type} (P : PhysicalNormalPlane) (X : I→PlaneIncidence P)
    (G : LinearMap.BilinForm ℝ Coord) (ξ : Coord→Coord) (t : ℝ) (i : I) : Coord :=
  projectedNormal G (P.triangle.movedTangentAxis ξ t 0) (P.triangle.movedTangentAxis ξ t 1)
    ((X i).after.movedLinear ξ t (P.physical (X i).ray))

theorem indexed_actualMovedSchur_commonRays {I : Type} {P : PhysicalNormalPlane}
    (X : I→PlaneIncidence P) (next : Equiv.Perm I)
    (sameCell : ∀ i,(X i).after=(X (next i)).before)
    (G : LinearMap.BilinForm ℝ Coord) (hG : ∀ x y,G x y=G y x) (ξ : Coord→Coord) (t : ℝ)
    (hn : tangentPairDet G (P.triangle.movedTangentAxis ξ t 0) (P.triangle.movedTangentAxis ξ t 1)≠0)
    (i : I) :
    let S := (X i).after
    let l := S.movedSquaredEdges G ξ t
    let u := (X i).ray
    let v := (X (next i)).ray
    (P.actualEdgeSchur S l u u,P.actualEdgeSchur S l v v,P.actualEdgeSchur S l u v)=
      (G (P.movedRay X G ξ t i) (P.movedRay X G ξ t i),
        G (P.movedRay X G ξ t (next i)) (P.movedRay X G ξ t (next i)),
        G (P.movedRay X G ξ t i) (P.movedRay X G ξ t (next i))) := by
  have hh := P.actualMovedSchur_eq_projectedPair (X i).after (X i).after_size G hG ξ t
  have hm := (X i).movedLinear_triangle_match ξ t
  have hd : tangentPairDet G ((X i).after.movedLinear ξ t (P.triangle.tangent (refAxis 0)))
      ((X i).after.movedLinear ξ t (P.triangle.tangent (refAxis 1)))≠0 := by
    simpa only [hm] using hn
  have hv : (X i).after.movedLinear ξ t (P.physical (X (next i)).ray)=
      (X (next i)).after.movedLinear ξ t (P.physical (X (next i)).ray) := by
    rw [sameCell i,(X (next i)).movedLinear_axis_match ξ t]
  dsimp only
  rw [hh _ _ hd,hh _ _ hd,hh _ _ hd]
  simp only [hm,hv,PhysicalNormalPlane.movedRay]

end
end SAQG.Sections.Gravity.ReggeInterpolation
