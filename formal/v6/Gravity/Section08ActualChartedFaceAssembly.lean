import Gravity.Section08ActualNormalChartSpacelike
import Gravity.GeometricFacetNormal

/-! The new shared facet is a genuine oriented proper tetrahedron
defined from its actual common vertex images. Its computed future
normal and all incident labels are canonical. The only branch datum
at the final constructor is the actual pair of apex signs. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology Matrix
noncomputable section
set_option maxHeartbeats 2050000

def boundaryFacetVertexLabel (j : Vtx) (i : FacetLabel) : Vtx :=
  match j with
  | none => some (cellCapVertexIndex 0 i)
  | some k => i.map k.succAbove

theorem AffineCell.actual_boundary_proper_vertex_label (S : AffineCell) (j : Vtx) (i : FacetLabel) :
    (S.boundaryProperParam j).vertex i=S.vertex (boundaryFacetVertexLabel j i) := by
  cases j with
  | none =>
    change (S.capProperParam 0).vertex i=S.vertex (some (cellCapVertexIndex 0 i))
    rw [S.capProper_vertex]
    rfl
  | some k =>
    cases i with
    | none => simp [AffineCell.boundaryProperParam,AffineCell.lowerProperParam,ProperParam.vertex,
        ProperParam.embed,AffineCell.vertex,boundaryFacetVertexLabel,simplexRefVertex,refVertex]
    | some l =>
      change S.base+S.physicalLinear (insertZeroCLM k (refAxis l))=
        S.base+S.physicalLinear (refAxis (k.succAbove l))
      rw [insertZeroCLM_axis]

theorem AffineCell.actual_boundary_vertex_rechart (S S' : AffineCell) (Ψ : Coord→Coord)
    (vertex : ∀ i,S'.vertex i=Ψ (S.vertex i)) (j : Vtx) (i : FacetLabel) :
    (S'.boundaryProperParam j).vertex i=Ψ ((S.boundaryProperParam j).vertex i) := by
  rw [S'.actual_boundary_proper_vertex_label,S.actual_boundary_proper_vertex_label,vertex]

theorem AffineCell.actual_apex_relative_to_boundary_base (S : AffineCell) (j : Vtx) :
    S.boundaryApexVector j=S.vertex j-(S.boundaryProperParam j).vertex none := by
  rw [S.actual_boundary_proper_vertex_label]
  cases j with
  | none => exact S.cap_apex_is_vertex_difference
  | some k => exact S.lower_apex_is_vertex_difference k

def ProperParam.actualSpacelikeFacet (P : ProperParam 3) (μ : ℝ) (hμ : 0<μ)
    (coerce : ∀ v,μ*‖v‖^2≤lorentz (P.tangent v) (P.tangent v)) : SpacelikeAffineFacet where
  base := P.base
  tangent := P.tangent
  gramDetPos := by
    have E : (fun i j : Fin 3=>lorentz (P.tangent (refAxis i)) (P.tangent (refAxis j)))=P.gram := by
      funext i j
      exact (P.gram_apply i j).symm
    rw [E]
    exact P.original_positive_det_from_facet_coercivity μ hμ coerce
  spacelike := fun v hv=>(mul_pos hμ (pow_pos (norm_pos_iff.mpr hv) _)).trans_le (coerce v)

theorem ProperParam.rebasedFacet_coercive (P : ProperParam 3) (σ : Equiv.Perm FacetLabel)
    (μ : ℝ) (hμ : 0<μ) (coerce : ∀ v,μ*‖v‖^2≤lorentz (P.tangent v) (P.tangent v)) :
    ∀ v,(μ/9)*‖v‖^2≤lorentz ((P.rebaseParam σ).tangent v) ((P.rebaseParam σ).tangent v) :=
  three_face_rebase_coercive P σ μ hμ.le coerce

structure ActualChartedInteriorFaceGeometry
    {U V : SpacelikeCell4} {u v : Vtx} {A : AdjacentSpacelikeFacet}
    (_I : TrueInteriorFace U V u v A) (U' V' : SpacelikeCell4) (Ψ : Coord→Coord) where
  facet : SpacelikeAffineFacet
  true_vertices : ∀ i,facet.toProperParam.vertex i=Ψ (A.facet.toProperParam.vertex i)
  future_vertices : ∀ i,(U'.S.boundaryProperParam u).vertex i=facet.toProperParam.vertex (_I.future_perm i)
  past_vertices : ∀ i,(V'.S.boundaryProperParam v).vertex i=facet.toProperParam.vertex (_I.past_perm i)
  future_geometry : ∀ i,facet.embed (simplexRefVertex i)=U'.S.vertex (A.futureVertex i)
  past_geometry : ∀ i,facet.embed (simplexRefVertex i)=V'.S.vertex (A.pastVertex i)

def TrueInteriorFace.actual_charted_face_geometry
    {U V : SpacelikeCell4} {u v : Vtx} {A : AdjacentSpacelikeFacet}
    (I : TrueInteriorFace U V u v A) (U' V' : SpacelikeCell4) (Ψ : Coord→Coord)
    (fV : ∀ i,U'.S.vertex i=Ψ (U.S.vertex i)) (pV : ∀ i,V'.S.vertex i=Ψ (V.S.vertex i))
    (μ : ℝ) (hμ : 0<μ)
    (coerce : ∀ x,μ*‖x‖^2≤lorentz ((U'.S.boundaryProperParam u).tangent x)
      ((U'.S.boundaryProperParam u).tangent x)) :
    ActualChartedInteriorFaceGeometry I U' V' Ψ := by
  let P := U'.S.boundaryProperParam u
  let σ := I.future_perm
  let Fp := P.rebaseParam σ
  let F := Fp.actualSpacelikeFacet (μ/9) (by positivity) (P.rebasedFacet_coercive σ μ hμ coerce)
  have e (i : FacetLabel) : F.toProperParam.vertex i=Ψ (A.facet.toProperParam.vertex i) := by
    change (P.rebaseParam σ).embed (simplexRefVertex i)=_
    rw [P.embed_rebased,rebase_reference_vertex]
    change (U'.S.boundaryProperParam u).vertex (σ.symm i)=_
    rw [U.S.actual_boundary_vertex_rechart U'.S Ψ fV u,I.future_vertices,σ.apply_symm_apply]
  refine ⟨F,e,?_,?_,?_,?_⟩
  · intro i
    rw [e,U.S.actual_boundary_vertex_rechart U'.S Ψ fV u,I.future_vertices]
  · intro i
    rw [e,V.S.actual_boundary_vertex_rechart V'.S Ψ pV v,I.past_vertices]
  · intro i
    change F.toProperParam.vertex i=U'.S.vertex (A.futureVertex i)
    rw [e,fV,I.future_cell]
    exact congrArg Ψ (A.future_geometry i)
  · intro i
    change F.toProperParam.vertex i=V'.S.vertex (A.pastVertex i)
    rw [e,pV,I.past_cell]
    exact congrArg Ψ (A.past_geometry i)

theorem SpacelikeAffineFacet.actual_computed_normal_perp_from_any_facet_vertex
    (F : SpacelikeAffineFacet) (i : FacetLabel) :
    flatPair F.computedNormal (F.toProperParam.vertex i-F.base)=0 := by
  change flatPair F.computedNormal ((F.base+F.tangent (simplexRefVertex i))-F.base)=0
  rw [show F.base+F.tangent (simplexRefVertex i)-F.base=F.tangent (simplexRefVertex i) by abel]
  exact F.computedNormal_perp _

theorem SpacelikeAffineFacet.actual_computed_apex_is_actual_vertex_side
    (F : SpacelikeAffineFacet) (S : AffineCell) (j : Vtx) (σ : Equiv.Perm FacetLabel)
    (pair : ∀ i,(S.boundaryProperParam j).vertex i=F.toProperParam.vertex (σ i)) :
    flatPair F.computedNormal (S.vertex j-F.base)=
      flatPair F.computedNormal (S.boundaryApexVector j) := by
  have cut : S.vertex j-F.base=S.boundaryApexVector j+
      (F.toProperParam.vertex (σ none)-F.base) := by
    rw [S.actual_apex_relative_to_boundary_base,pair]
    abel
  rw [cut,map_add,F.actual_computed_normal_perp_from_any_facet_vertex,add_zero]

def ActualChartedInteriorFaceGeometry.orientedActualFacet
    {U V : SpacelikeCell4} {u v : Vtx} {A : AdjacentSpacelikeFacet}
    {I : TrueInteriorFace U V u v A} {U' V' : SpacelikeCell4} {Ψ : Coord→Coord}
    (K : ActualChartedInteriorFaceGeometry I U' V' Ψ)
    (future : flatPair K.facet.computedNormal (U'.S.boundaryApexVector u)<0)
    (past : 0<flatPair K.facet.computedNormal (V'.S.boundaryApexVector v)) :
    AdjacentSpacelikeFacet where
  future := U'.S
  past := V'.S
  futureVertex := A.futureVertex
  pastVertex := A.pastVertex
  facet := K.facet
  future_geometry := K.future_geometry
  past_geometry := K.past_geometry
  normal := K.facet.computedNormal
  normalUnit := K.facet.computedNormal_unit
  normalFuture := K.facet.computedNormal_future
  normalFacet := K.facet.computedNormal_perp
  futureSide := by
    refine ⟨u,?_⟩
    change flatPair K.facet.computedNormal (U'.S.vertex u-K.facet.base)<0
    rwa [K.facet.actual_computed_apex_is_actual_vertex_side U'.S u I.future_perm K.future_vertices]
  pastSide := by
    refine ⟨v,?_⟩
    change 0<flatPair K.facet.computedNormal (V'.S.vertex v-K.facet.base)
    rwa [K.facet.actual_computed_apex_is_actual_vertex_side V'.S v I.past_perm K.past_vertices]

def ActualChartedInteriorFaceGeometry.orientedActualPair
    {U V : SpacelikeCell4} {u v : Vtx} {A : AdjacentSpacelikeFacet}
    {I : TrueInteriorFace U V u v A} {U' V' : SpacelikeCell4} {Ψ : Coord→Coord}
    (K : ActualChartedInteriorFaceGeometry I U' V' Ψ)
    (future : flatPair K.facet.computedNormal (U'.S.boundaryApexVector u)<0)
    (past : 0<flatPair K.facet.computedNormal (V'.S.boundaryApexVector v)) :
    TrueInteriorFace U' V' u v (K.orientedActualFacet future past) :=
  ⟨rfl,rfl,I.future_perm,I.past_perm,K.future_vertices,K.past_vertices,future,past⟩

#print axioms TrueInteriorFace.actual_charted_face_geometry
#print axioms ActualChartedInteriorFaceGeometry.orientedActualFacet
#print axioms ActualChartedInteriorFaceGeometry.orientedActualPair
end
end SAQG.Sections.Gravity.ReggeInterpolation
