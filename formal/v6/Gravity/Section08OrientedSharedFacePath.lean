import Gravity.Section08ActualAffineChartPath
import Gravity.Section08NormalOrientationPath

/-! Conditional only on the actual spacelike cell homotopies (which
can be constructed from the derivative tolerance), the true recharted
proper tetrahedron admits the original oriented incidence. Fitting
or assuming the endpoint apex signs is unnecessary. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2300000

structure OriginalChartedOrientedFacePath
    {U V : SpacelikeCell4} {u v : Vtx} {A : AdjacentSpacelikeFacet}
    (I : TrueInteriorFace U V u v A) (Ψ : Coord→Coord) (CU CV : ℝ→SpacelikeCell4) where
  face : ℝ→AdjacentSpacelikeFacet
  paired : ∀ s∈Icc (0:ℝ) 1,TrueInteriorFace (CU s) (CV s) u v (face s)
  vertices : ∀ s∈Icc (0:ℝ) 1,∀ i,(face s).facet.toProperParam.vertex i=
    actualAffineChartPath Ψ s (A.facet.toProperParam.vertex i)
  futureLabel : ∀ s∈Icc (0:ℝ) 1,(face s).futureVertex=A.futureVertex
  pastLabel : ∀ s∈Icc (0:ℝ) 1,(face s).pastVertex=A.pastVertex
  tangent_continuous : ContinuousOn (fun s=>(face s).facet.tangent) (Icc (0:ℝ) 1)
  initialFacet : (face 0).facet=A.facet
  initialNormal : (face 0).normal=A.normal
  outside : ∀ s∉Icc (0:ℝ) 1,face s=A

def original_actual_normal_chart_oriented_face_path
    {U V : SpacelikeCell4} {u v : Vtx} {A : AdjacentSpacelikeFacet}
    (I : TrueInteriorFace U V u v A) (Ψ : Coord→Coord)
    (CU CV : ℝ→SpacelikeCell4)
    (futureV : ∀ s∈Icc (0:ℝ) 1,∀ i,(CU s).S.vertex i=actualAffineChartPath Ψ s (U.S.vertex i))
    (pastV : ∀ s∈Icc (0:ℝ) 1,∀ i,(CV s).S.vertex i=actualAffineChartPath Ψ s (V.S.vertex i))
    (futureT : ContinuousOn (fun s=>((CU s).S.boundaryProperParam u).tangent) (Icc (0:ℝ) 1))
    (μ : ℝ) (hμ : 0<μ)
    (coerce : ∀ s∈Icc (0:ℝ) 1,∀ x,μ*‖x‖^2≤lorentz (((CU s).S.boundaryProperParam u).tangent x)
      (((CU s).S.boundaryProperParam u).tangent x)) :
    OriginalChartedOrientedFacePath I Ψ CU CV := by
  classical
  let G (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :=
    I.actual_charted_face_geometry (CU s) (CV s) (actualAffineChartPath Ψ s)
      (futureV s hs) (pastV s hs) μ hμ (coerce s hs)
  let F : ℝ→SpacelikeAffineFacet := fun s=>if hs : s∈Icc (0:ℝ) 1 then (G s hs).facet else A.facet
  have EF (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : F s=(G s hs).facet := by
    unfold F
    rw [dite_eq_left hs]
  have Ft : ContinuousOn (fun s=>(F s).tangent) (Icc (0:ℝ) 1) := by
    refine (futureT.clm_comp (continuous_const (y:=rebaseLinear I.future_perm)).continuousOn).congr ?_
    intro s hs
    change (F s).tangent=((CU s).S.boundaryProperParam u).tangent.comp (rebaseLinear I.future_perm)
    rw [EF s hs]
    rfl
  have Vf (j : Vtx) : ContinuousOn (fun s=>(CU s).S.vertex j) (Icc (0:ℝ) 1) := by
    have E : Continuous (fun s=>actualAffineChartPath Ψ s (U.S.vertex j)) := by unfold actualAffineChartPath; fun_prop
    exact E.continuousOn.congr (fun s hs=>futureV s hs j)
  have Vp (j : Vtx) : ContinuousOn (fun s=>(CV s).S.vertex j) (Icc (0:ℝ) 1) := by
    have E : Continuous (fun s=>actualAffineChartPath Ψ s (V.S.vertex j)) := by unfold actualAffineChartPath; fun_prop
    exact E.continuousOn.congr (fun s hs=>pastV s hs j)
  have zero : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have initialVertices (i : FacetLabel) : (F 0).toProperParam.vertex i=A.facet.toProperParam.vertex i := by
    rw [EF 0 zero,(G 0 zero).true_vertices]
    simp [actualAffineChartPath]
  have initialParam : (F 0).toProperParam=A.facet.toProperParam := by
    apply ProperParam.equal_of_embed_eq
    funext v
    rw [ProperParam.embed_barycentric,ProperParam.embed_barycentric]
    simp only [initialVertices]
  have initialF : F 0=A.facet := by
    have b := congrArg ProperParam.base initialParam
    have t := congrArg ProperParam.tangent initialParam
    change (F 0).base=A.facet.base at b
    change (F 0).tangent=A.facet.tangent at t
    generalize F 0 = F₀ at *
    generalize A.facet = A₀ at *
    cases F₀
    cases A₀
    simp_all
  have initialN : (F 0).computedNormal=A.normal := by
    rw [initialF]
    exact (A.facet.normal_unique A.normal A.normalUnit A.normalFuture A.normalFacet).symm
  have UV (j : Vtx) : (CU 0).S.vertex j=U.S.vertex j := by
    simpa [actualAffineChartPath] using futureV 0 zero j
  have PV (j : Vtx) : (CV 0).S.vertex j=V.S.vertex j := by
    simpa [actualAffineChartPath] using pastV 0 zero j
  have initialFU : flatPair (F 0).computedNormal ((CU 0).S.boundaryApexVector u)<0 := by
    rw [initialN]
    cases u with
    | none => rw [AffineCell.cap_apex_is_vertex_difference,UV,UV,←AffineCell.cap_apex_is_vertex_difference]; exact I.future_apex
    | some k => rw [AffineCell.lower_apex_is_vertex_difference,UV,UV,←AffineCell.lower_apex_is_vertex_difference]; exact I.future_apex
  have initialPV : 0<flatPair (F 0).computedNormal ((CV 0).S.boundaryApexVector v) := by
    rw [initialN]
    cases v with
    | none => rw [AffineCell.cap_apex_is_vertex_difference,PV,PV,←AffineCell.cap_apex_is_vertex_difference]; exact I.past_apex
    | some k => rw [AffineCell.lower_apex_is_vertex_difference,PV,PV,←AffineCell.lower_apex_is_vertex_difference]; exact I.past_apex
  have fo (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      flatPair (G s hs).facet.computedNormal ((CU s).S.boundaryApexVector u)<0 := by
    rw [←EF s hs]
    exact (actual_computed_facet_apex_sign_persists F CU u I.future_perm Ft Vf
      (fun t ht i=>by rw [EF t ht]; exact (G t ht).future_vertices i) hs).2.mpr initialFU
  have po (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      0<flatPair (G s hs).facet.computedNormal ((CV s).S.boundaryApexVector v) := by
    rw [←EF s hs]
    exact (actual_computed_facet_apex_sign_persists F CV v I.past_perm Ft Vp
      (fun t ht i=>by rw [EF t ht]; exact (G t ht).past_vertices i) hs).1.mpr initialPV
  let A' : ℝ→AdjacentSpacelikeFacet := fun s=>if hs : s∈Icc (0:ℝ) 1 then (G s hs).orientedActualFacet (fo s hs) (po s hs) else A
  have EA (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : A' s=(G s hs).orientedActualFacet (fo s hs) (po s hs) := by
    unfold A'
    rw [dite_eq_left hs]
  have EH (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : (A' s).facet=F s := by rw [EA s hs,EF s hs]; rfl
  refine ⟨A',?_,?_,?_,?_,?_,(EH 0 zero).trans initialF,?_,?_⟩
  · intro s hs
    rw [EA s hs]
    exact (G s hs).orientedActualPair (fo s hs) (po s hs)
  · intro s hs i
    rw [EH s hs,EF s hs]
    exact (G s hs).true_vertices i
  · intro s hs
    rw [EA s hs]
    rfl
  · intro s hs
    rw [EA s hs]
    rfl
  · apply Ft.congr
    intro s hs
    exact congrArg SpacelikeAffineFacet.tangent (EH s hs)
  · rw [EA 0 zero]
    change (G 0 zero).facet.computedNormal=A.normal
    rwa [←EF 0 zero]
  · intro s hs
    unfold A'
    rw [dite_eq_right hs]

#print axioms original_actual_normal_chart_oriented_face_path
end
end SAQG.Sections.Gravity.ReggeInterpolation
