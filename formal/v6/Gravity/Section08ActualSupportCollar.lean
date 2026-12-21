import Gravity.Section08SupportAwareWeakFlux
import Gravity.Section08ActualRechartedHingeResponse
import Gravity.ReggeAdaptiveHingeGeometry
import Gravity.ReggeAdaptiveVariation

/-! Original source-side collar geometry. A genuine point on a full
proper simplex facet or triangle lies in the cell's actual affine
geometry. Keeping cells whose balls fit the larger ball retains the
whole star of every triangle meeting the inner test support. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory Metric AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000

theorem AffineCell.original_whole_boundary_param_subset_simplex
    (S : AffineCell) (j : Vtx) :
    (S.boundaryProperParam j).embed '' solid 3⊆S.physicalSimplex := by
  rintro _ ⟨y,hy,rfl⟩
  cases j with
  | none =>
    change (S.capProperParam 0).embed y∈_
    rw [S.capProperParam_embed]
    exact ⟨_,(insertNth_solid _ _ _).2 ⟨hy,⟨(height_nonneg hy),le_rfl⟩⟩,rfl⟩
  | some k =>
    change (S.lowerProperParam k).embed y∈_
    rw [S.lowerProperParam_embed]
    change S.chartMap (k.insertNth 0 y)∈_
    exact ⟨_,(insertNth_solid _ _ _).2 ⟨hy,⟨le_rfl,height_nonneg hy⟩⟩,rfl⟩

theorem ProperParam.original_same_physical_vertices_image {n : ℕ} (P Q : ProperParam n)
    (σ : Equiv.Perm (Option (Fin n))) (v : ∀ i,P.vertex i=Q.vertex (σ i)) :
    P.embed '' solid n=Q.embed '' solid n := by
  rw [P.image_solid_eq_vertexHull,Q.image_solid_eq_vertexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨σ i,(v i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨σ.symm i,by rw [v,σ.apply_symm_apply]⟩

theorem original_affine_cell_retained_by_inner_ball
    (c x : Coord) (s r a : ℝ) (margin : s+2*a≤r) (S : AffineCell)
    (shape : S.h≤a) (xs : x∈ball c s) (cx : x∈closedBall S.base S.h) :
    closedBall S.base S.h⊆ball c r := by
  intro y hy
  rw [mem_ball] at xs ⊢
  rw [mem_closedBall] at hy cx
  have e := dist_triangle y S.base x
  have b := dist_triangle y x c
  rw [dist_comm S.base x] at e
  linarith

theorem original_whole_face_outside_test_for_dropped_cell
    (S : AffineCell) (j : Vtx) (c : Coord) (s r a : ℝ)
    (margin : s+2*a≤r) (shape : S.h≤a)
    (φ : Coord→ℝ) (inside : tsupport φ⊆ball c s)
    (drop : ¬closedBall S.base S.h⊆ball c r) :
    Disjoint (tsupport φ) ((S.boundaryProperParam j).embed '' solid 3) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have H := S.original_whole_boundary_param_subset_simplex j hy
  rw [S.physicalSimplex_eq_registeredHull] at H
  exact drop (original_affine_cell_retained_by_inner_ball c x s r a margin S shape
    (inside hx) (S.simplex_subset_ball H))

theorem original_artificial_crossed_face_has_zero_flux
    {U V : SpacelikeCell4} {u v : Vtx} {A : AdjacentSpacelikeFacet}
    (I : TrueInteriorFace U V u v A) (c : Coord) (s r a : ℝ)
    (margin : s+2*a≤r) (shape : V.S.h≤a) (φ : Coord→ℝ) (hφ : ContDiff ℝ 2 φ)
    (inside : tsupport φ⊆ball c s) (drop : ¬closedBall V.S.base V.S.h⊆ball c r)
    (axis : Coord) :
    (∫ x,derivativeIn axis φ x ∂(U.S.boundaryProperParam u).measure)=0 := by
  have H := original_whole_face_outside_test_for_dropped_cell V.S v c s r a margin shape φ inside drop
  have A₁ := (U.S.boundaryProperParam u).original_same_physical_vertices_image A.facet.toProperParam
    I.future_perm I.future_vertices
  have A₂ := (V.S.boundaryProperParam v).original_same_physical_vertices_image A.facet.toProperParam
    I.past_perm I.past_vertices
  rw [A₂,←A₁] at H
  exact (U.S.boundaryProperParam u).testDerivative_zero_of_disjoint φ hφ axis H

theorem original_whole_triangle_off_test_if_star_cell_dropped
    {Q T E H : ℕ→Type} (R : PhysicalFiniteRefinement Q T E H) (n : ℕ) (h : H n)
    (i : actualHingeCircuitIndex R n h) (c : Coord) (s r a : ℝ)
    (margin : s+2*a≤r) (shape : (R.cell n (R.incidentCell n h i)).S.h≤a)
    (φ : Coord→ℝ) (inside : tsupport φ⊆ball c s)
    (drop : let S := (R.cell n (R.incidentCell n h i)).S
      ¬closedBall S.base S.h⊆ball c r) :
    Disjoint (tsupport φ) ((actualHingePlane R n h).triangle.embed '' solid 2) := by
  apply Set.disjoint_left.mpr
  rintro _ hx ⟨y,hy,rfl⟩
  let S := (R.cell n (R.incidentCell n h i)).S
  have hxC : (actualHingePlane R n h).triangle.embed y∈closedBall S.base S.h := by
    dsimp [S]
    rw [R.incidentCell_matches]
    exact ((R.registry n).indexedIncidence h i).triangle_in_after_ball y hy
  exact drop (original_affine_cell_retained_by_inner_ball c _ s r a margin S shape (inside hx) hxC)

#print axioms AffineCell.original_whole_boundary_param_subset_simplex
#print axioms original_affine_cell_retained_by_inner_ball
#print axioms original_artificial_crossed_face_has_zero_flux
#print axioms original_whole_triangle_off_test_if_star_cell_dropped
end
end SAQG.Sections.Gravity.ReggeInterpolation
