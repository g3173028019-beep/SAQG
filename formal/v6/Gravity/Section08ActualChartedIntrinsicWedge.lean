import Gravity.Section08ActualSameVertexWedge
import Gravity.Section08ActualOrientedMeshWedges

/-! Exact same-edge nonlinear wedge readback in the actual restricted
oriented atlas. The local artificial boundary creates no dynamical
hinge labels. Every chosen endpoint index is recovered from the
actual distinct vertices, rather than stipulated as a numerical match. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2450000

theorem AffineCell.actual_vertex_indices_injective (S : AffineCell) (hS : 0<S.h) :
    Function.Injective S.vertex := by
  intro i j h
  have E := S.chartMap_injective hS (show S.chartMap (refVertex i)=S.chartMap (refVertex j) from h)
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      have A := congrFun E j
      simp [refVertex,axis] at A
  | some i =>
    cases j with
    | none =>
      have A := congrFun E i
      simp [refVertex,axis] at A
    | some j =>
      by_contra ne
      have C : i≠j := fun h=>ne (congrArg some h)
      have A := congrFun E i
      simp [refVertex,axis,C.symm] at A

theorem actual_chart_transport_facet_labels
    {P P' : PhysicalNormalPlane} (X : PlaneIncidence P) (Y : PlaneIncidence P')
    (after : Bool) (Ψ : Coord→Coord) (hT : 0<(Y.facetCell after).h)
    (vertices : ∀ i,(Y.facetCell after).vertex i=Ψ ((X.facetCell after).vertex i))
    (facet : ∀ i,Y.A.facet.toProperParam.vertex i=Ψ (X.A.facet.toProperParam.vertex i)) :
    Y.facetVertexLabel after=X.facetVertexLabel after := by
  have reg {Q : PhysicalNormalPlane} (Z : PlaneIncidence Q) (i : FacetLabel) :
      Z.A.facet.toProperParam.vertex i=(Z.facetCell after).vertex (Z.facetVertexLabel after i) := by
    unfold PlaneIncidence.facetCell PlaneIncidence.facetVertexLabel PlaneIncidence.after PlaneIncidence.before
    cases Z.side <;> cases after <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    all_goals first | exact Z.A.future_geometry i | exact Z.A.past_geometry i
  funext i
  apply (Y.facetCell after).actual_vertex_indices_injective hT
  rw [←reg Y i,facet,reg X i,vertices]

theorem actual_chart_transport_hinge_labels
    {P P' : PhysicalNormalPlane} (X : PlaneIncidence P) (Y : PlaneIncidence P')
    (Ψ : Coord→Coord) (vertices : ∀ i,Y.after.vertex i=Ψ (X.after.vertex i))
    (triangle : ∀ i,P'.triangle.vertex i=Ψ (P.triangle.vertex i)) (i : Option (Fin 2)) :
    Y.afterHingeVertex i=X.afterHingeVertex i := by
  apply Y.after.actual_vertex_indices_injective Y.after_size
  rw [Y.afterHingeVertex_physical,triangle,vertices,X.afterHingeVertex_physical]

theorem actual_intrinsic_wedge_from_transported_vertices
    {P P' : PhysicalNormalPlane} (X Y : PlaneIncidence P) (X' Y' : PlaneIncidence P')
    (Ψ : Coord→Coord) (old : X.after=Y.before) (new : X'.after=Y'.before)
    (vertices : ∀ j,X'.after.vertex j=Ψ (X.after.vertex j))
    (facX : ∀ j,X'.A.facet.toProperParam.vertex j=Ψ (X.A.facet.toProperParam.vertex j))
    (facY : ∀ j,Y'.A.facet.toProperParam.vertex j=Ψ (Y.A.facet.toProperParam.vertex j))
    (triangle : ∀ j,P'.triangle.vertex j=Ψ (P.triangle.vertex j))
    (labelX : X'.i=X.i) (labelY : Y'.i=Y.i) (sideX : X'.side=X.side) (sideY : Y'.side=Y.side)
    (l : Vtx→Vtx→ℝ) (symm : ∀ i j,l i j=l j i) (hD : P.edgeTangentDet X.after l≠0) (pos : Bool) :
    P'.actualEdgeWedge X'.after l pos X'.ray Y'.ray=P.actualEdgeWedge X.after l pos X.ray Y.ray := by
  let J := X.after.vertexJacobian Ψ
  have Vx : ∀ j,(X'.facetCell true).vertex j=Ψ ((X.facetCell true).vertex j) := vertices
  have Vy : ∀ j,(Y'.facetCell false).vertex j=Ψ ((Y.facetCell false).vertex j) := by
    intro j
    change Y'.before.vertex j=Ψ (Y.before.vertex j)
    rw [←old,←new]
    exact vertices j
  have HX := actual_same_vertices_registered_facet_tangent X X' true Ψ X.after_size Vx
    (actual_chart_transport_facet_labels X X' true Ψ X'.after_size Vx facX) labelX
  have hY : 0<(Y.facetCell false).h := by change 0<Y.before.h; rw [←old]; exact X.after_size
  have hY' : 0<(Y'.facetCell false).h := by change 0<Y'.before.h; rw [←new]; exact X'.after_size
  have HY := actual_same_vertices_registered_facet_tangent Y Y' false Ψ hY Vy
    (actual_chart_transport_facet_labels Y Y' false Ψ hY' Vy facY) labelY
  have HX' : ∀ v,(X'.A.lowerChart X'.i).tangent v=J ((X.A.lowerChart X.i).tangent v) := HX
  have HY' : ∀ v,(Y'.A.lowerChart Y'.i).tangent v=J ((Y.A.lowerChart Y.i).tangent v) := by
    intro v
    rw [HY]
    change Y.before.vertexJacobian Ψ _=X.after.vertexJacobian Ψ _
    rw [old]
  obtain ⟨c,hc,a,b,U⟩ := registered_transported_plane_ray_mod_hinge X X' J labelX sideX HX'
  obtain ⟨d,hd,a',b',V⟩ := registered_transported_plane_ray_mod_hinge Y Y' J labelY sideY HY'
  have tangent (i : Fin 2) : P'.triangle.tangent (refAxis i)=J (P.triangle.tangent (refAxis i)) := by
    rw [←P'.triangle.vertex_spoke,←P.triangle.vertex_spoke,triangle,triangle,
      ←X.afterHingeVertex_physical,←X.afterHingeVertex_physical]
    exact (X.after.vertexJacobian_edge X.after_size Ψ _ _).symm
  exact actual_same_vertex_wedge_from_conormals X.after X'.after J l symm
    (actual_same_vertices_recovered_pair _ _ X.after_size X'.after_size Ψ vertices l)
    hD X.ray Y.ray X'.ray Y'.ray pos (tangent 0) (tangent 1) c d hc hd a b a' b' U V

#print axioms AffineCell.actual_vertex_indices_injective
#print axioms actual_chart_transport_facet_labels
#print axioms actual_chart_transport_hinge_labels
#print axioms actual_intrinsic_wedge_from_transported_vertices
end
end SAQG.Sections.Gravity.ReggeInterpolation
