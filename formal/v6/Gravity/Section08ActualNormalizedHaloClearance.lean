import Gravity.Section08ActualNormalizedLocalData
import Gravity.Section08ActualChartedHalo
import Gravity.Section08ActualChartedExterior

/-! Strict separation of whole target halo triangles and exposed
tetrahedra now follows from actual original small cells and the exact
normal chart distortion, not an assumption about individual samples.
Only the literal physical exterior clearance is a premise. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric Function AffineStar GeodesicBVP SimplexStokes
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3950000
set_option synthInstance.maxSize 690

theorem actual_proper_param_fits_cell_from_literal_vertices {d : ℕ} (F : ProperParam d)
    (S : AffineCell) (a : ℝ) (a0 : 0≤a) (size : S.h≤a)
    (vertex : ∀ i,∃ j : Vtx,F.vertex i=S.vertex j) :
    F.embed '' solid d⊆S.physicalSimplex ∧ ‖F.tangent‖≤(d:ℝ)*a := by
  constructor
  · rw [F.image_solid_eq_vertexHull,S.physicalSimplex_eq_registeredHull]
    apply convexHull_mono
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,e⟩ := vertex i
    exact ⟨j,e.symm⟩
  · apply F.tangent_norm_le_dimensions a a0
    intro i
    obtain ⟨j0,e0⟩ := vertex none
    obtain ⟨j,e⟩ := vertex (some i)
    rw [←F.vertex_spoke,e,e0]
    exact (S.side_length_le j0 j).trans size

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}

theorem original_actual_normalized_halo_and_exterior_clearance
    (G : PhysicalGeodesicHistory R) (time : ℝ) (c : Coord) (J : Coord≃L[ℝ]Coord)
    (m D r τ a : ℝ) (N : ActualNormalizedLocalFields G time c J m D r τ)
    (hr : 0<r) (a0 : 0≤a) (aSmall : a≤r/1024)
    (dSmall : (4/3:ℝ)*(τ+‖G.Γ (time,c)‖*r)≤1/3)
    (size : ∀ q,(R.cell n q).S.h≤a)
    (φ w : Coord→ℝ) (localTest : tsupport φ⊆ball c (r/16)) (mapSupport : tsupport w⊆N.Ξ '' tsupport φ)
    (phys : ∀ f : E n,∀ x∈tsupport φ,∀ y∈
        (((R.cell n ((R.face n).occurrence (.inr f)).1).S).boundaryProperParam ((R.face n).occurrence (.inr f)).2).embed '' solid 3,
        r/32≤‖y-x‖)
    (P : ActualOrientedLocalMesh R n (originalCellInCollar R n c (r/8)) N.Ξ) :
    (∀ t i,originalRestrictedStarLabel R n (originalCellInCollar R n c (r/8)) t i=none→
      Disjoint (tsupport w) ((((P.facePath 1 t).facet.triangleProperParam i).embed '' solid 2))) ∧
    (∀ e,Disjoint (tsupport w) ((actualRechartedRetainedExteriorProperParam R n c (r/8) N.Ξ P e).embed '' solid 3)) := by
  let keep := originalCellInCollar R n c (r/8)
  let Δ := closedBall c (r/4)
  have oldScope (q : {q : Q n // keep q}) (y : Coord) (hy : y∈(R.cell n q.1).S.physicalSimplex) : y∈Δ := by
    have B := (R.cell n q.1).S.simplex_subset_ball
      ((R.cell n q.1).S.physicalSimplex_eq_registeredHull ▸ hy)
    exact ball_subset_closedBall (ball_subset_ball (by linarith only [hr]) (q.2 B))
  have xIn (x : Coord) (hx : x∈tsupport φ) : x∈Δ :=
    ball_subset_closedBall (ball_subset_ball (by linarith only [hr]) (localTest hx))
  have co (x : Coord) (hx : x∈Δ) (y : Coord) (hy : y∈Δ) :
      (2/3:ℝ)*‖y-x‖≤‖N.Ξ y-N.Ξ x‖ := by
    have E := (N.secant y hy x hx).trans (mul_le_mul_of_nonneg_right dSmall (norm_nonneg _))
    have B := norm_sub_le (N.Ξ y-N.Ξ x) (N.Ξ y-N.Ξ x-(y-x))
    rw [show N.Ξ y-N.Ξ x-(N.Ξ y-N.Ξ x-(y-x))=y-x by abel] at B
    linarith only [E,B]
  have help {d : ℕ} (F : ProperParam d) (q : {q : Q n // keep q})
      (vertex : ∀ i,∃ j : Vtx,F.vertex i=(R.cell n q.1).S.vertex j) :
      ‖F.tangent‖≤(d:ℝ)*a ∧
      (∀ x∈tsupport φ,∀ v∈solid d,(2/3:ℝ)*‖F.embed v-x‖≤‖N.Ξ (F.embed v)-N.Ξ x‖) ∧
      (∀ v∈solid d,∀ j,‖N.Ξ (F.vertex j)-N.Ξ (F.embed v)‖≤2*‖F.vertex j-F.embed v‖) := by
    obtain ⟨si,st⟩ := actual_proper_param_fits_cell_from_literal_vertices F (R.cell n q.1).S a a0 (size _) vertex
    have ev (v : Ref d) (hv : v∈solid d) : F.embed v∈Δ := oldScope q _ (si ⟨v,hv,rfl⟩)
    refine ⟨st,fun x hx v hv=>co x (xIn x hx) _ (ev v hv),?_⟩
    intro v hv j
    obtain ⟨l,e⟩ := vertex j
    have E : F.vertex j∈Δ := by
      rw [e]
      apply oldScope q
      rw [(R.cell n q.1).S.physicalSimplex_eq_registeredHull]
      exact subset_convexHull ℝ _ ⟨l,rfl⟩
    exact N.lip _ E _ (ev v hv)
  constructor
  · intro t i zero
    let q := originalRetainedFaceSideCell R n keep t true
    let F := ((R.registry n).A t.1).facet.triangleProperParam i
    have face := (R.face n).interior t.1
    have verts (l : Option (Fin 2)) : ∃ j : Vtx,F.vertex l=(R.cell n q.1).S.vertex j := by
      obtain ⟨k,e⟩ := ((R.registry n).A t.1).facet.triangleVertex_in_facet i l
      change F.vertex l=((R.registry n).A t.1).facet.toProperParam.vertex k at e
      let j := face.future_perm.symm k
      refine ⟨boundaryFacetVertexLabel ((R.face n).occurrence (.inl (t.1,true))).2 j,?_⟩
      have H := face.future_vertices j
      rw [face.future_perm.apply_symm_apply] at H
      exact e.trans (H.symm.trans ((R.cell n q.1).S.actual_boundary_proper_vertex_label _ _))
    obtain ⟨T,C,L⟩ := help F q verts
    exact P.actual_normal_target_halo_outside_support c (r/16) (r/8) a 2 (2/3) (by norm_num) (by norm_num)
      size φ w localTest mapSupport t i zero (by
        change 2*‖F.tangent‖<(2/3:ℝ)*(r/8-(r/16+2*a))
        norm_num at T; linarith only [T,aSmall,hr]) C L
  · intro e
    let q : {q : Q n // keep q} := ⟨((R.face n).occurrence e.1).1,e.2.1⟩
    let F := originalRetainedExteriorProperParam R n c (r/8) e
    have verts (i : Option (Fin 3)) : ∃ j : Vtx,F.vertex i=(R.cell n q.1).S.vertex j :=
      ⟨_,(R.cell n q.1).S.actual_boundary_proper_vertex_label _ _⟩
    obtain ⟨T,C,L⟩ := help F q verts
    exact actual_normal_target_exposed_outside_support R n c (r/16) (r/8) a (r/32) 2 (2/3)
      (by linarith only [aSmall,hr]) (by norm_num) (by norm_num) size φ w localTest phys
      N.Ξ mapSupport P e (by
        change 2*‖F.tangent‖<(2/3:ℝ)*(r/32)
        norm_num at T; linarith only [T,aSmall,hr]) C L

#print axioms actual_proper_param_fits_cell_from_literal_vertices
#print axioms original_actual_normalized_halo_and_exterior_clearance
end
end SAQG.Sections.Gravity.ReggeInterpolation
