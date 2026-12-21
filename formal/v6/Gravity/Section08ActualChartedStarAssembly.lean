import Gravity.Section08ActualChartedFaceAssembly
import Gravity.Section08ActualRetainedStars

/-! Every actual retained closed star is reconstructed from the
proper triangle/facet vertex images in the target chart. None of
the coefficients of its wedges are independent fitted variables.
Once the computed conormal side is transported, the exact circuit
closes by the original registered incidence identity. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped Topology
noncomputable section
set_option maxHeartbeats 1950000

theorem actual_triangle_vertex_rechart_from_tetrahedron
    (A B : SpacelikeAffineFacet) (Ψ : Coord→Coord)
    (vertices : ∀ i,B.toProperParam.vertex i=Ψ (A.toProperParam.vertex i))
    (j : TriangleLabel) (k : Option (Fin 2)) :
    (B.triangleProperParam j).vertex k=Ψ ((A.triangleProperParam j).vertex k) := by
  have cap (i : Fin 3) : B.embed (refAxis i)=Ψ (A.embed (refAxis i)) := vertices (some i)
  cases j with
  | none =>
    change (B.capProperParam 0).vertex k=Ψ ((A.capProperParam 0).vertex k)
    rw [B.capProper_vertex,A.capProper_vertex]
    apply cap
  | some j =>
    change (B.lowerProperParam j).vertex k=Ψ ((A.lowerProperParam j).vertex k)
    cases k with
    | none =>
      simpa [SpacelikeAffineFacet.lowerProperParam,SpacelikeAffineFacet.toProperParam,
        ProperParam.vertex,ProperParam.embed,simplexRefVertex] using vertices none
    | some k =>
      change B.embed (j.insertNth 0 (refAxis k))=Ψ (A.embed (j.insertNth 0 (refAxis k)))
      rw [insertZero_refAxis]
      exact cap (j.succAbove k)

variable {T H : Type} (D : PhysicalDevelopedRegistry T H) (keep : T→Prop)

def actual_reference_face_kept_in_closed_star (h : H)
    (retained : ∀ e∈D.walk h,keep e.1) : {t : T // keep t} :=
  ⟨(D.ref h).1,retained (D.ref h) ((D.covers h _).mpr (D.ref_on_hinge h))⟩

def actual_charted_closed_star_plane
    (A' : {t : T // keep t}→AdjacentSpacelikeFacet) (h : H)
    (retained : ∀ e∈D.walk h,keep e.1) : PhysicalNormalPlane :=
  PhysicalNormalPlane.ofIncidence (A' (actual_reference_face_kept_in_closed_star D keep h retained)) (D.ref h).2

def actual_charted_closed_star_entry (h : H) (retained : ∀ e∈D.walk h,keep e.1)
    (i : Fin (D.walk h).length) : {t : T // keep t}×TriangleLabel :=
  (⟨((D.walk h)[i.val]).1,retained ((D.walk h)[i.val]) (List.getElem_mem i.isLt)⟩,((D.walk h)[i.val]).2)

def actual_charted_closed_star_incidence
    (A' : {t : T // keep t}→AdjacentSpacelikeFacet) (Ψ : Coord→Coord)
    (mapped : ∀ t i,(A' t).facet.toProperParam.vertex i=Ψ ((D.A t.1).facet.toProperParam.vertex i))
    (h : H) (retained : ∀ e∈D.walk h,keep e.1)
    (i : Fin (D.walk h).length) :
    PlaneIncidence (actual_charted_closed_star_plane D keep A' h retained) := by
  let e := (D.walk h)[i.val]
  let e' := actual_charted_closed_star_entry D keep h retained i
  let r := actual_reference_face_kept_in_closed_star D keep h retained
  have H : D.hinge e=h := (D.covers h e).mp (List.getElem_mem i.isLt)
  refine ⟨A' e'.1,e'.2,D.perm e,?_⟩
  intro j
  change ((A' e'.1).facet.triangleProperParam e'.2).vertex j=
    ((A' r).facet.triangleProperParam (D.ref h).2).vertex (D.perm e j)
  rw [actual_triangle_vertex_rechart_from_tetrahedron (D.A e'.1.1).facet (A' e'.1).facet Ψ (mapped e'.1),
    actual_triangle_vertex_rechart_from_tetrahedron (D.A r.1).facet (A' r).facet Ψ (mapped r)]
  apply congrArg Ψ
  change ((D.A e.1).facet.triangleProperParam e.2).vertex j=
    (physicalAnchor D.A (D.ref h)).triangle.vertex (D.perm e j)
  rw [←H]
  exact D.physical_vertices e j

theorem actual_charted_closed_star_plane_vertex
    (A' : {t : T // keep t}→AdjacentSpacelikeFacet) (Ψ : Coord→Coord)
    (mapped : ∀ t i,(A' t).facet.toProperParam.vertex i=Ψ ((D.A t.1).facet.toProperParam.vertex i))
    (h : H) (retained : ∀ e∈D.walk h,keep e.1) (i : Option (Fin 2)) :
    (actual_charted_closed_star_plane D keep A' h retained).triangle.vertex i=
      Ψ ((physicalAnchor D.A (D.ref h)).triangle.vertex i) :=
  actual_triangle_vertex_rechart_from_tetrahedron (D.A (D.ref h).1).facet
    (A' (actual_reference_face_kept_in_closed_star D keep h retained)).facet Ψ
    (mapped (actual_reference_face_kept_in_closed_star D keep h retained)) (D.ref h).2 i

theorem actual_charted_closed_star_matches
    (A' : {t : T // keep t}→AdjacentSpacelikeFacet) (Ψ : Coord→Coord)
    (mapped : ∀ t i,(A' t).facet.toProperParam.vertex i=Ψ ((D.A t.1).facet.toProperParam.vertex i))
    (cell : AffineCell→AffineCell)
    (cellFuture : ∀ t,(A' t).future=cell (D.A t.1).future)
    (cellPast : ∀ t,(A' t).past=cell (D.A t.1).past)
    (h : H) (retained : ∀ e∈D.walk h,keep e.1)
    (side : ∀ i,(actual_charted_closed_star_incidence D keep A' Ψ mapped h retained i).side=
      (D.indexedIncidence h i).side) :
    ∀ i,(actual_charted_closed_star_incidence D keep A' Ψ mapped h retained i).after=
      (actual_charted_closed_star_incidence D keep A' Ψ mapped h retained (finRotate _ i)).before := by
  let X := actual_charted_closed_star_incidence D keep A' Ψ mapped h retained
  have E (i : Fin (D.walk h).length) : (X i).after=cell (D.indexedIncidence h i).after ∧
      (X i).before=cell (D.indexedIncidence h i).before := by
    let t := (actual_charted_closed_star_entry D keep h retained i).1
    have f : (X i).A.future=cell (D.indexedIncidence h i).A.future := by
      change (A' t).future=_
      rw [(D.indexedIncidence_facet_label h i).1]
      exact cellFuture t
    have p : (X i).A.past=cell (D.indexedIncidence h i).A.past := by
      change (A' t).past=_
      rw [(D.indexedIncidence_facet_label h i).1]
      exact cellPast t
    change (X i).after=cell (D.indexedIncidence h i).after ∧
      (X i).before=cell (D.indexedIncidence h i).before
    unfold PlaneIncidence.after PlaneIncidence.before
    rw [show (X i).side=(D.indexedIncidence h i).side from side i]
    cases (D.indexedIncidence h i).side
    · exact ⟨p,f⟩
    · exact ⟨f,p⟩
  intro i
  change (X i).after=(X (finRotate _ i)).before
  rw [(E i).1,(E (finRotate _ i)).2,D.indexedIncidence_matches]

#print axioms actual_triangle_vertex_rechart_from_tetrahedron
#print axioms actual_charted_closed_star_incidence
#print axioms actual_charted_closed_star_plane_vertex
#print axioms actual_charted_closed_star_matches
end
end SAQG.Sections.Gravity.ReggeInterpolation
