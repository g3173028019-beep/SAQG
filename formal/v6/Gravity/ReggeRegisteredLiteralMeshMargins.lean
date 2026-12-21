import Gravity.ReggeRegisteredLiteralFaceMargins
import Gravity.ReggeStarScaleComparability

/-! Uniform normalized hinge/facet Gram inequalities along the actual
finite refinement's registered incidences. The radius is the true max
incident cell scale; comparability uses the common physical edge rather
than quasiuniformity of the entire mesh. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000

theorem PhysicalDevelopedRegistry.anchor_triangle_first_spoke_ne {T H : Type}
    (D : PhysicalDevelopedRegistry T H) (h : H) :
    (physicalAnchor D.A (D.ref h)).triangle.tangent (refAxis 0)≠0 := by
  let P := (physicalAnchor D.A (D.ref h)).triangle
  let A := D.A (D.ref h).1
  let i := (D.ref h).2
  have hp : 0<P.gram.det := by
    change 0<(A.facet.triangleProperParam i).gram.det
    rw [A.triangle_is_lower,SpacelikeAffineFacet.lower_proper_gram_eq]
    exact (A.lowerChart i).lowerGram_pos _
  intro hz
  apply hp.ne'
  apply Matrix.det_eq_zero_of_row_eq_zero 0
  intro j
  rw [P.gram_apply,hz,←flatPair_apply,map_zero,LinearMap.zero_apply]

theorem PhysicalDevelopedRegistry.indexedAfter_hinge_scale_ratio {Q T E H : Type} {cell : Q→SpacelikeCell4}
    (D : PhysicalDevelopedRegistry T H) (M : MeshFaceIncidences Q T E cell D.A)
    (C : ℝ) (hC : 0≤C) (shape : ∀ q,‖((cell q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (h : H) (i : Fin (D.walk h).length) : D.localHingeScale h≤C*(D.indexedIncidence h i).after.h := by
  have hs (j : Fin (D.walk h).length) :
      ‖((D.indexedIncidence h j).after.frame.symm : Coord→L[ℝ] Coord)‖≤C := by
    rw [←M.indexedActualAfterCell_matches D h j]
    exact shape _
  exact ((D.indexedIncidence h (D.maxIncidentIndex h)).registered_star_size_comparable
    (D.indexedIncidence h i) C hC (hs _) (hs _) (D.anchor_triangle_first_spoke_ne h)).1

theorem UniformCausalShape.actual_normalized_margins {Q T E H : ℕ→Type}
    {R : PhysicalFiniteRefinement Q T E H} (Ashape : UniformCausalShape R)
    (C : ℝ) (hC : 0<C)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (n : ℕ) (h : H n) (i : Fin ((R.registry n).walk h).length) :
    let D := R.registry n
    let e := (D.walk h)[i.val]
    ActualNormalizedLowerFaceMargins ((D.A e.1).lowerChart e.2) (lowerLabel e.2)
      (D.localHingeScale h) (Ashape.margin/(81*C^2)) := by
  dsimp only
  let D := R.registry n
  let M := R.face n
  let e := (D.walk h)[i.val]
  let b : Bool := match (D.incidence e).side with | .left => true | .right => false
  let q := (M.occurrence (.inl (e.1,b))).1
  let U := R.cell n (M.occurrence (.inl (e.1,true))).1
  let V := R.cell n (M.occurrence (.inl (e.1,false))).1
  have eqQ : q=M.indexedActualAfterCell D h i := by
    unfold q b MeshFaceIncidences.indexedActualAfterCell MeshFaceIncidences.actualAfterCell
    change (M.occurrence (.inl (e.1,match (D.incidence e).side with
      | .left => true | .right => false))).1=_
    cases (D.incidence e).side <;> rfl
  have he : (R.cell n q).S=(D.indexedIncidence h i).after := by
    rw [eqQ]; exact M.indexedActualAfterCell_matches D h i
  have hEq : (if b then U.S.h else V.S.h)=(D.indexedIncidence h i).after.h := by
    rw [←he]
    cases hb : b <;> simp [hb,U,V,q]
  refine (M.interior e.1).actual_lower_margins_from_literal_cell b e.2
    (D.localHingeScale h) C Ashape.margin (D.localHingeScale_pos h) hC Ashape.margin_pos
    ?_ ?_ ?_
  · rw [hEq]; exact D.indexedAfter_size_le_hingeScale h i
  · rw [hEq]; exact D.indexedAfter_hinge_scale_ratio M C hC.le (shape n) h i
  · intro w
    cases hb : b
    · simpa [hb,V] using Ashape.facet_strict n
        (M.occurrence (.inl (e.1,false))).1 (M.occurrence (.inl (e.1,false))).2 w
    · simpa [hb,U] using Ashape.facet_strict n
        (M.occurrence (.inl (e.1,true))).1 (M.occurrence (.inl (e.1,true))).2 w

#print axioms PhysicalDevelopedRegistry.anchor_triangle_first_spoke_ne
#print axioms PhysicalDevelopedRegistry.indexedAfter_hinge_scale_ratio
#print axioms UniformCausalShape.actual_normalized_margins
end
end SAQG.Sections.Gravity.ReggeInterpolation
