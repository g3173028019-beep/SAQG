import Gravity.Section08ChartedSupportClearance
import Gravity.Section08OriginalCollarWeakIdentity

/-! A literal dropped original cell puts the entire halo triangle or
cut tetrahedron a positive distance from the old test. This
separation is preserved under the true coordinate chart and its
actual affine vertex reconstruction. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2550000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}
variable {Ψ : Coord→Coord}

theorem ActualOrientedLocalMesh.actual_normal_target_halo_outside_support
    (c : Coord) (s r a A m : ℝ) (hA : 0≤A) (hm : 0≤m)
    (shape : ∀ q,(R.cell n q).S.h≤a)
    (φ w : Coord→ℝ) (inside : tsupport φ⊆ball c s) (mappedSupport : tsupport w⊆Ψ '' tsupport φ)
    (P : ActualOrientedLocalMesh R n (originalCellInCollar R n c r) Ψ)
    (t : (R.face n).RetainedPair (originalCellInCollar R n c r))
    (i : TriangleLabel)
    (halo : originalRestrictedStarLabel R n (originalCellInCollar R n c r) t i=none)
    (bound : A*‖(((R.registry n).A t.1).facet.triangleProperParam i).tangent‖<m*(r-(s+2*a)))
    (coLip : ∀ x∈tsupport φ,∀ v∈solid 2,
      m*‖(((R.registry n).A t.1).facet.triangleProperParam i).embed v-x‖≤
        ‖Ψ ((((R.registry n).A t.1).facet.triangleProperParam i).embed v)-Ψ x‖)
    (lip : ∀ v∈solid 2,∀ j,let F := ((R.registry n).A t.1).facet.triangleProperParam i
      ‖Ψ (F.vertex j)-Ψ (F.embed v)‖≤A*‖F.vertex j-F.embed v‖) :
    Disjoint (tsupport w) (((P.facePath 1 t).facet.triangleProperParam i).embed '' solid 2) := by
  classical
  let D := R.registry n
  let M := R.face n
  let K := originalCellInCollar R n c r
  let h := D.hinge (t.1,i)
  let F := (D.A t.1).facet.triangleProperParam i
  let F' := (P.facePath 1 t).facet.triangleProperParam i
  have inactive : ¬OriginalFullStarRetained R n K h := by
    intro hh
    unfold originalRestrictedStarLabel at halo
    have hh' : OriginalFullStarRetained R n (originalCellInCollar R n c r) ((R.registry n).hinge (t.1,i)) := hh
    rw [dite_eq_left hh'] at halo
    contradiction
  unfold OriginalFullStarRetained at inactive
  push Not at inactive
  obtain ⟨e,he,noboth⟩ := inactive
  have dropped : ∃ b : Bool,¬K (M.occurrence (.inl (e.1,b))).1 := by
    by_cases h : K (M.occurrence (.inl (e.1,true))).1
    · exact ⟨false,fun hf=>noboth h hf⟩
    · exact ⟨true,h⟩
  obtain ⟨b,drop⟩ := dropped
  let U := (R.cell n (M.occurrence (.inl (e.1,b))).1).S
  have oldSpace (x : Coord) (hx : x∈tsupport φ) (v : Ref 2) (hv : v∈solid 2) :
      r-(s+2*a)≤‖F.embed v-x‖ := by
    have image : F.embed '' solid 2=(actualHingePlane R n h).triangle.embed '' solid 2 :=
      F.original_same_physical_vertices_image _ (D.perm (t.1,i)) (D.physical_vertices (t.1,i))
    have y : F.embed v∈(actualHingePlane R n h).triangle.embed '' solid 2 :=
      image ▸ (show F.embed v∈F.embed '' solid 2 from ⟨v,hv,rfl⟩)
    exact actual_dropped_cell_gives_strict_source_clearance U a (shape _) c s r drop x (F.embed v)
      (inside hx) (original_actual_star_triangle_inside_incident_pair_balls R n h e he (F.embed v) y b)
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have vertex (j : FacetLabel) : (P.facePath 1 t).facet.toProperParam.vertex j=
      Ψ ((D.A t.1).facet.toProperParam.vertex j) := by
    have V := P.path.vertices 1 t j
    unfold originalLocalChartTimeMap at V
    rw [ite_eq_left one] at V
    simpa [actualAffineChartPath] using V
  exact (actual_recharted_entire_face_disjoint_from_true_image_test F F' Ψ (tsupport φ)
    (r-(s+2*a)) A m hA hm bound
    (actual_triangle_vertex_rechart_from_tetrahedron (D.A t.1).facet (P.facePath 1 t).facet Ψ vertex i)
    oldSpace coLip lip).mono_left mappedSupport

#print axioms ActualOrientedLocalMesh.actual_normal_target_halo_outside_support
end
end SAQG.Sections.Gravity.ReggeInterpolation
