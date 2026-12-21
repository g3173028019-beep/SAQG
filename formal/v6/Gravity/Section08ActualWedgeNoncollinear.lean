import Gravity.Section08ConormalOrientationPath
import Gravity.Section08ActualChartedFaceAssembly

/-! Two genuinely distinct spacelike boundary facets of the same
4-simplex cannot have equal future normals. The common physical hinge
coordinate then has a nonzero oriented determinant on their two actual
positive unit rays. The omitted facet labels must describe different
geometric faces; this is the source's no-backtracking wedge case. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes SAQG.Gravity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem actual_boundaryFacetVertexLabel_onto_off_apex
    (j i : Vtx) (h : i≠j) : ∃ k, boundaryFacetVertexLabel j k=i := by
  cases j with
  | none =>
    cases i with
    | none => exact (h rfl).elim
    | some a =>
      refine ⟨(cellCapVertexIndex 0).symm a,?_⟩
      simp [boundaryFacetVertexLabel]
  | some j =>
    cases i with
    | none => exact ⟨none,rfl⟩
    | some i =>
      rcases j.eq_self_or_eq_succAbove i with he|⟨k,hk⟩
      · exfalso
        exact h (congrArg some he)
      · exact ⟨some k,congrArg some hk.symm⟩

theorem actual_proper_facet_own_vertex_difference_perp
    (C : SpacelikeCell4) (A : AdjacentSpacelikeFacet) (j : Vtx) (σ : Equiv.Perm FacetLabel)
    (m : ∀ i,(C.S.boundaryProperParam j).vertex i=A.facet.toProperParam.vertex (σ i))
    (i k : Vtx) (hi : i≠j) (hk : k≠j) :
    flatPair A.normal (C.S.vertex i-C.S.vertex k)=0 := by
  obtain ⟨u,hu⟩ := actual_boundaryFacetVertexLabel_onto_off_apex j i hi
  obtain ⟨v,hv⟩ := actual_boundaryFacetVertexLabel_onto_off_apex j k hk
  have E (l : FacetLabel) : flatPair A.normal (A.facet.toProperParam.vertex l-A.facet.base)=0 := by
    rw [A.normal_from_edge_gram]
    exact A.facet.actual_computed_normal_perp_from_any_facet_vertex l
  rw [←hu,←hv,←C.S.actual_boundary_proper_vertex_label,
    ←C.S.actual_boundary_proper_vertex_label,m,m]
  rw [show A.facet.toProperParam.vertex (σ u)-A.facet.toProperParam.vertex (σ v)=
    (A.facet.toProperParam.vertex (σ u)-A.facet.base)-
      (A.facet.toProperParam.vertex (σ v)-A.facet.base) by abel,
    map_sub,E,E,sub_zero]

theorem actual_same_simplex_distinct_future_normals_ne
    (C : SpacelikeCell4) (A B : AdjacentSpacelikeFacet) (j l : Vtx) (different : j≠l)
    (σ τ : Equiv.Perm FacetLabel)
    (mA : ∀ i,(C.S.boundaryProperParam j).vertex i=A.facet.toProperParam.vertex (σ i))
    (mB : ∀ i,(C.S.boundaryProperParam l).vertex i=B.facet.toProperParam.vertex (τ i)) :
    A.normal≠B.normal := by
  classical
  have size : ({j,l} : Finset Vtx).card<(Finset.univ : Finset Vtx).card := by
    have S : (Finset.univ : Finset Vtx).card=5 := by decide
    rw [S]
    exact Finset.card_le_two.trans_lt (by decide)
  obtain ⟨k,-,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  have ko : k≠j ∧ k≠l := by simpa using hm
  have c (i k : Vtx) (hi : i≠j) (hk : k≠j) :
      flatPair A.normal (C.S.vertex i-C.S.vertex k)=0 :=
    actual_proper_facet_own_vertex_difference_perp C A j σ mA i k hi hk
  have cmp := actual_proper_facet_own_vertex_difference_perp C B l τ mB j k different ko.2
  have nz : flatPair A.normal (C.S.boundaryApexVector j)≠0 := by
    rw [A.normal_from_edge_gram]
    exact actual_computed_facet_apex_pair_nonzero A.facet C j σ mA
  let k₀ := boundaryFacetVertexLabel j none
  have k0 : k₀≠j := by
    cases j with
    | none => simp [k₀,boundaryFacetVertexLabel]
    | some a => simp [k₀,boundaryFacetVertexLabel]
  have Va : (C.S.boundaryProperParam j).vertex none=C.S.vertex k₀ :=
    C.S.actual_boundary_proper_vertex_label j none
  intro e
  apply nz
  rw [C.S.actual_apex_relative_to_boundary_base,Va]
  rw [show C.S.vertex j-C.S.vertex k₀=
    (C.S.vertex j-C.S.vertex k)+(C.S.vertex k-C.S.vertex k₀) by abel,
    map_add,c k k₀ ko.1 k0,add_zero,e,cmp]

theorem actual_positive_unit_ray_eq_of_zero_wedge (u v : NVec ℝ)
    (u₀ : 0<u.axis) (v₀ : 0<v.axis) (u₁ : eta u u=1) (v₁ : eta v v=1)
    (hz : SignedGramAngle.orientedArea u v=0) : u=v := by
  let r := v.axis/u.axis
  have hr : 0<r := div_pos v₀ u₀
  have a : r*u.axis=v.axis := div_mul_cancel₀ _ u₀.ne'
  have t : r*u.time=v.time := by
    dsimp [r]
    rw [div_mul_eq_mul_div,div_eq_iff u₀.ne']
    unfold SignedGramAngle.orientedArea at hz
    linarith only [hz,mul_comm v.axis u.time,mul_comm v.time u.axis]
  have sq : r*r=1 := by
    have e : eta v v=r*r*eta u u := by
      unfold eta
      rw [←a,←t]
      ring
    rw [v₁,u₁,mul_one] at e
    exact e.symm
  have q : r=1 := by nlinarith [mul_pos hr (show 0<r+1 by linarith)]
  rw [q,one_mul] at a t
  cases u
  cases v
  simp_all

theorem actual_same_simplex_distinct_facet_wedge_nonzero
    {P : PhysicalNormalPlane} (X Y : PlaneIncidence P)
    (C : SpacelikeCell4) (j l : Vtx) (different : j≠l)
    (σ τ : Equiv.Perm FacetLabel)
    (mX : ∀ i,(C.S.boundaryProperParam j).vertex i=X.A.facet.toProperParam.vertex (σ i))
    (mY : ∀ i,(C.S.boundaryProperParam l).vertex i=Y.A.facet.toProperParam.vertex (τ i)) :
    SignedGramAngle.orientedArea X.ray Y.ray≠0 := by
  intro hz
  have e := actual_positive_unit_ray_eq_of_zero_wedge X.ray Y.ray
    X.ray_future_axis Y.ray_future_axis X.ray_unit Y.ray_unit hz
  apply actual_same_simplex_distinct_future_normals_ne C X.A Y.A j l different σ τ mX mY
  rw [←X.ray_swap,←Y.ray_swap,e]

#print axioms actual_boundaryFacetVertexLabel_onto_off_apex
#print axioms actual_proper_facet_own_vertex_difference_perp
#print axioms actual_same_simplex_distinct_future_normals_ne
#print axioms actual_positive_unit_ray_eq_of_zero_wedge
#print axioms actual_same_simplex_distinct_facet_wedge_nonzero
end
end SAQG.Sections.Gravity.ReggeInterpolation
