import Gravity.Section08ActualWedgeNoncollinear

/-! The physical starting wedge determines that the two fixed omitted
labels are different. Maintaining the same geometric face registrations,
not an independent no-backtracking or strict-angle assumption, then
keeps the determinant nonzero over the entire rechart path. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes SAQG.Gravity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem actual_physical_plane_coordinate_readback (P : PhysicalNormalPlane) (v : NVec ℝ) :
    P.coordinate (P.physical v)=v := by
  cases v with
  | mk t a =>
    have h : flatPair P.m P.n=0 := (flatPair_comm _ _).trans P.nm
    change (⟨-flatPair P.n (t • P.n+a • P.m),
      flatPair P.m (t • P.n+a • P.m)⟩ : NVec ℝ)=⟨t,a⟩
    simp [map_add,map_smul,P.nn,P.mm,P.nm,h,smul_eq_mul]

theorem actual_same_simplex_same_facet_rays_eq
    {P : PhysicalNormalPlane} (X Y : PlaneIncidence P)
    (C : SpacelikeCell4) (j : Vtx) (σ τ : Equiv.Perm FacetLabel)
    (mX : ∀ i,(C.S.boundaryProperParam j).vertex i=X.A.facet.toProperParam.vertex (σ i))
    (mY : ∀ i,(C.S.boundaryProperParam j).vertex i=Y.A.facet.toProperParam.vertex (τ i)) :
    X.ray=Y.ray := by
  let W := σ.symm.trans τ
  have w (i : FacetLabel) : X.A.facet.toProperParam.vertex i=Y.A.facet.toProperParam.vertex (W i) := by
    have h := (mX (σ.symm i)).symm.trans (mY (σ.symm i))
    simpa [W] using h
  have hP := properFace_tangent_perp_match Y.A.facet.toProperParam X.A.facet.toProperParam
    W w X.A.normal X.A.normalFacet
  have eq : X.A.normal=Y.A.normal :=
    (Y.A.facet.normal_unique X.A.normal X.A.normalUnit X.A.normalFuture hP).trans
      Y.A.normal_from_edge_gram.symm
  have z : P.physical (normalSwap X.ray)=P.physical (normalSwap Y.ray) := by
    rw [X.ray_swap,Y.ray_swap,eq]
  have rd := congrArg P.coordinate z
  simp only [actual_physical_plane_coordinate_readback] at rd
  exact congrArg normalSwap rd

theorem actual_registered_wedge_initial_distinct_labels
    {P : PhysicalNormalPlane} (X Y : PlaneIncidence P)
    (C : SpacelikeCell4) (j l : Vtx)
    (σ τ : Equiv.Perm FacetLabel)
    (mX : ∀ i,(C.S.boundaryProperParam j).vertex i=X.A.facet.toProperParam.vertex (σ i))
    (mY : ∀ i,(C.S.boundaryProperParam l).vertex i=Y.A.facet.toProperParam.vertex (τ i))
    (strict : SignedGramAngle.orientedArea X.ray Y.ray≠0) :
    j≠l := by
  intro h
  subst l
  apply strict
  rw [actual_same_simplex_same_facet_rays_eq X Y C j σ τ mX mY]
  unfold SignedGramAngle.orientedArea
  ring

theorem actual_registered_same_cell_wedge_sign_persists
    (P : ℝ→PhysicalNormalPlane) (X Y : ∀ t : ℝ,PlaneIncidence (P t))
    (C : ℝ→SpacelikeCell4) (j l : Vtx)
    (σ τ : Equiv.Perm FacetLabel)
    (mX : ∀ t∈Icc (0:ℝ) 1,∀ i,
      ((C t).S.boundaryProperParam j).vertex i=(X t).A.facet.toProperParam.vertex (σ i))
    (mY : ∀ t∈Icc (0:ℝ) 1,∀ i,
      ((C t).S.boundaryProperParam l).vertex i=(Y t).A.facet.toProperParam.vertex (τ i))
    (cXt : ContinuousOn (fun t=>(X t).ray.time) (Icc (0:ℝ) 1))
    (cXa : ContinuousOn (fun t=>(X t).ray.axis) (Icc (0:ℝ) 1))
    (cYt : ContinuousOn (fun t=>(Y t).ray.time) (Icc (0:ℝ) 1))
    (cYa : ContinuousOn (fun t=>(Y t).ray.axis) (Icc (0:ℝ) 1))
    (start : SignedGramAngle.orientedArea (X 0).ray (Y 0).ray≠0)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let a := fun u=>SignedGramAngle.orientedArea (X u).ray (Y u).ray
    (0<a t ↔ 0<a 0) ∧ (a t<0 ↔ a 0<0) := by
  have h0 : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have nd := actual_registered_wedge_initial_distinct_labels (X 0) (Y 0) (C 0)
    j l σ τ (mX 0 h0) (mY 0 h0) start
  exact actual_oriented_ray_wedge_sign_persists (fun u=>(X u).ray) (fun u=>(Y u).ray)
    cXt cXa cYt cYa
    (fun u hu=>actual_same_simplex_distinct_facet_wedge_nonzero (X u) (Y u) (C u)
      j l nd σ τ (mX u hu) (mY u hu)) ht

#print axioms actual_physical_plane_coordinate_readback
#print axioms actual_same_simplex_same_facet_rays_eq
#print axioms actual_registered_wedge_initial_distinct_labels
#print axioms actual_registered_same_cell_wedge_sign_persists
end
end SAQG.Sections.Gravity.ReggeInterpolation
