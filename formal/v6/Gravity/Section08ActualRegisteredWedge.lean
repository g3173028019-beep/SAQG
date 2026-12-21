import Gravity.Section08TransportedWedgeData
import Gravity.ReggeRegisteredGeodesicArea

/-! The two real wedge rays in the registered cell follow from the
shared facet labels of that very cell; the exact anchor triangle
tangents similarly follow from their registered vertices. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1550000

def PlaneIncidence.facetCell {P : PhysicalNormalPlane} (X : PlaneIncidence P) (after : Bool) : AffineCell :=
  if after then X.after else X.before

def PlaneIncidence.facetVertexLabel {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (after : Bool) : FacetLabel→Vtx :=
  match X.side, after with
  | .left, true | .right, false => X.A.futureVertex
  | .left, false | .right, true => X.A.pastVertex

theorem PlaneIncidence.registered_facet_tangent_span {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (after : Bool) (v : Ref 3) :
    X.A.facet.tangent v=tangentialVector ((X.facetCell after).vertex ∘ X.facetVertexLabel after) v := by
  rw [X.A.tangent_is_true_span]
  unfold PlaneIncidence.facetCell PlaneIncidence.facetVertexLabel PlaneIncidence.after PlaneIncidence.before
  cases X.side <;> cases after <;>
    simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    congr 1
    funext i
    exact X.A.same_vertices i

theorem actual_registered_facet_tangent_rechart
    {P P' : PhysicalNormalPlane} (X : PlaneIncidence P) (Y : PlaneIncidence P')
    (after : Bool) (Ψ : Coord→Coord) (J : Coord≃L[ℝ] Coord) (L : ℝ)
    (hL : 0<L) (hN : ‖(J : Coord→L[ℝ] Coord)‖≤L)
    (cell : Y.facetCell after=(X.facetCell after).transportCell Ψ J L hL hN)
    (labels : Y.facetVertexLabel after=X.facetVertexLabel after) (label : Y.i=X.i) :
    ∀ v,(Y.A.lowerChart Y.i).tangent v=J ((X.A.lowerChart X.i).tangent v) := by
  let S := X.facetCell after
  let T := Y.facetCell after
  let j := X.facetVertexLabel after
  have H (a b : Vtx) : T.vertex b-T.vertex a=J (S.vertex b-S.vertex a) := by
    have E (i : Vtx) : T.vertex i=Ψ S.base+J (S.vertex i-S.base) := by
      change T=S.transportCell Ψ J L hL hN at cell
      rw [cell]
      have A : S.vertex i-S.base=S.physicalLinear (refVertex i) := by
        unfold AffineCell.vertex AffineCell.physicalLinear
        abel
      change Ψ S.base+(L*S.h) • rescalingEquiv L hL (J (S.frame (refVertex i)))=_
      rw [A,rescalingEquiv_apply,smul_smul,show L*S.h*L⁻¹=S.h by field_simp [hL.ne']]
      change Ψ S.base+S.h • J (S.frame (refVertex i))=Ψ S.base+J (S.h • S.frame (refVertex i))
      rw [map_smul]
    rw [E a,E b,map_sub]
    simp only [map_sub]
    abel
  have tangent (v : Ref 3) : Y.A.facet.tangent v=J (X.A.facet.tangent v) := by
    rw [Y.registered_facet_tangent_span after,X.registered_facet_tangent_span after,labels]
    change tangentialVector (T.vertex ∘ j) v=J (tangentialVector (S.vertex ∘ j) v)
    simp only [tangentialVector,Function.comp_apply,map_sum,map_smul,H]
  intro v
  rw [label]
  cases X.i with
  | none =>
    change Y.A.facet.tangent (rebaseLinear (capSwap 0) v)=J (X.A.facet.tangent (rebaseLinear (capSwap 0) v))
    exact tangent _
  | some k => exact tangent v

theorem actual_triangle_tangent_recharted_from_vertices
    (P P' : PhysicalNormalPlane) (S : AffineCell) (Ψ : Coord→Coord)
    (J : Coord≃L[ℝ] Coord) (L : ℝ) (hL : 0<L) (hN : ‖(J : Coord→L[ℝ] Coord)‖≤L)
    (hS : 0<S.h) (hJ : (J : Coord→L[ℝ] Coord)=S.vertexJacobian Ψ)
    (tag : Option (Fin 2)→Vtx)
    (old : ∀ i,P.triangle.vertex i=S.vertex (tag i))
    (new : ∀ i,P'.triangle.vertex i=(S.transportCell Ψ J L hL hN).vertex (tag i))
    (j : Fin 2) :
    P'.triangle.tangent (refAxis j)=J (P.triangle.tangent (refAxis j)) := by
  rw [←P'.triangle.vertex_spoke,←P.triangle.vertex_spoke,new,new,old,old,
    S.transportCell_vertex Ψ J L hL hN hS hJ,S.transportCell_vertex Ψ J L hL hN hS hJ]
  have H (x : Coord) : J x=S.vertexJacobian Ψ x :=
    congrArg (fun D : Coord→L[ℝ] Coord=>D x) hJ
  rw [H,S.vertexJacobian_edge hS]

/-- Actual unsigned representatives come from the registered faces.
The side and pos data are the one preserved physical branch orientation,
not numerical wedge or area equalities. -/
theorem actual_recharted_registered_wedge
    {P P' : PhysicalNormalPlane} (X Y : PlaneIncidence P) (X' Y' : PlaneIncidence P')
    (Ψ : Coord→Coord) (J : Coord≃L[ℝ] Coord) (L : ℝ)
    (hL : 0<L) (hN : ‖(J : Coord→L[ℝ] Coord)‖≤L)
    (hJ : (J : Coord→L[ℝ] Coord)=X.after.vertexJacobian Ψ)
    (S : X.after=Y.before) (S' : X'.after=Y'.before)
    (cell : X'.after=X.after.transportCell Ψ J L hL hN)
    (labels : X'.i=X.i ∧ Y'.i=Y.i)
    (side : X'.side=X.side ∧ Y'.side=Y.side)
    (faceX : X'.facetVertexLabel true=X.facetVertexLabel true)
    (faceY : Y'.facetVertexLabel false=Y.facetVertexLabel false)
    (hinge : ∀ i,X'.afterHingeVertex i=X.afterHingeVertex i)
    (l : Vtx→Vtx→ℝ) (symm : ∀ i j,l i j=l j i) (hD : P.edgeTangentDet X.after l≠0)
    (pos : Bool) :
    P'.actualEdgeWedge X'.after l pos X'.ray Y'.ray=P.actualEdgeWedge X.after l pos X.ray Y.ray := by
  have CX : X'.facetCell true=(X.facetCell true).transportCell Ψ J L hL hN := cell
  have CY : Y'.facetCell false=(Y.facetCell false).transportCell Ψ J L hL hN := by
    change Y'.before=Y.before.transportCell Ψ J L hL hN
    rw [←S,←S',cell]
  have HX := actual_registered_facet_tangent_rechart X X' true Ψ J L hL hN CX faceX labels.1
  have HY := actual_registered_facet_tangent_rechart Y Y' false Ψ J L hL hN CY faceY labels.2
  obtain ⟨c,hc,a,b,HU⟩ := registered_transported_plane_ray_mod_hinge X X' J labels.1 side.1 HX
  obtain ⟨e,he,a',b',HV⟩ := registered_transported_plane_ray_mod_hinge Y Y' J labels.2 side.2 HY
  have old (i : Option (Fin 2)) : P.triangle.vertex i=X.after.vertex (X.afterHingeVertex i) :=
    (X.afterHingeVertex_physical i).symm
  have new (i : Option (Fin 2)) : P'.triangle.vertex i=
      (X.after.transportCell Ψ J L hL hN).vertex (X.afterHingeVertex i) := by
    rw [←hinge,←cell]
    exact (X'.afterHingeVertex_physical i).symm
  have Jt (i : Fin 2) := actual_triangle_tangent_recharted_from_vertices P P' X.after Ψ J L hL hN
    X.after_size hJ X.afterHingeVertex old new i
  rw [cell]
  exact transported_actual_wedge_from_conormals X.after Ψ J L hL hN X.after_size l symm hD
    X.ray Y.ray X'.ray Y'.ray pos (Jt 0) (Jt 1) c e hc he a b a' b' HU HV

#print axioms actual_registered_facet_tangent_rechart
#print axioms actual_triangle_tangent_recharted_from_vertices
#print axioms actual_recharted_registered_wedge
end
end SAQG.Sections.Gravity.ReggeInterpolation
