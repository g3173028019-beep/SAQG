import Gravity.Section08ActualCellRestriction

/-! Active stars are exactly the original whole cyclic walks retained
by the physical inner-ball collar. A missing original face makes
that whole hinge disjoint from the compact test support. The
retained crossing sum then computes the literal original defect. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory Metric AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2300000

variable {Q T E H : ℕ→Type} (R : PhysicalFiniteRefinement Q T E H) (n : ℕ)

def OriginalFullStarRetained (K : Q n→Prop) (h : H n) : Prop :=
  ∀ e∈(R.registry n).walk h,
    K ((R.face n).occurrence (.inl (e.1,true))).1 ∧ K ((R.face n).occurrence (.inl (e.1,false))).1

def originalRestrictedStarLabel (K : Q n→Prop)
    (t : (R.face n).RetainedPair K) (i : TriangleLabel) :
    Option {h : H n // OriginalFullStarRetained R n K h} := by
  classical
  exact if E : OriginalFullStarRetained R n K ((R.registry n).hinge (t.1,i)) then
    some ⟨(R.registry n).hinge (t.1,i),E⟩ else none

theorem original_actual_star_triangle_inside_incident_pair_balls
    (h : H n) (e : T n×TriangleLabel) (he : e∈(R.registry n).walk h)
    (x : Coord) (hx : x∈(actualHingePlane R n h).triangle.embed '' solid 2) :
    (∀ b : Bool,let S := (R.cell n ((R.face n).occurrence (.inl (e.1,b))).1).S
      x∈closedBall S.base S.h) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp he
  let D := R.registry n
  let i : Fin (D.walk h).length := ⟨j,hj⟩
  let e' := (D.walk h)[i.val]
  let X := D.indexedIncidence h i
  obtain ⟨y,hy,rfl⟩ := hx
  have after := X.triangle_in_after_ball y hy
  have before := D.triangle_in_indexed_before_ball h i y hy
  change (actualHingePlane R n h).triangle.embed y∈closedBall (D.indexedIncidence h i).after.base
    (D.indexedIncidence h i).after.h at after
  rw [D.indexedIncidence_after] at after
  rw [D.indexedIncidence_before] at before
  change (actualHingePlane R n h).triangle.embed y∈closedBall (D.incidence e').after.base
    (D.incidence e').after.h at after
  change (actualHingePlane R n h).triangle.embed y∈closedBall (D.incidence e').before.base
    (D.incidence e').before.h at before
  have J := (R.face n).interior e'.1
  intro b
  change (actualHingePlane R n h).triangle.embed y∈
    closedBall (R.cell n ((R.face n).occurrence (.inl (e'.1,b))).1).S.base
      (R.cell n ((R.face n).occurrence (.inl (e'.1,b))).1).S.h
  have AA : (D.incidence e').A=D.A e'.1 := rfl
  cases S : (D.incidence e').side <;>
    cases b
  · rw [J.past_cell]
    simpa only [PlaneIncidence.after,S,AA] using after
  · rw [J.future_cell]
    simpa only [PlaneIncidence.before,S,AA] using before
  · rw [J.past_cell]
    simpa only [PlaneIncidence.before,S,AA] using before
  · rw [J.future_cell]
    simpa only [PlaneIncidence.after,S,AA] using after

theorem original_dropped_full_star_off_whole_test
    (h : H n) (c : Coord) (s r a : ℝ) (margin : s+2*a≤r)
    (shape : ∀ q,(R.cell n q).S.h≤a) (φ : Coord→ℝ) (inside : tsupport φ⊆ball c s)
    (drop : ¬OriginalFullStarRetained R n (fun q=>closedBall (R.cell n q).S.base (R.cell n q).S.h⊆ball c r) h) :
    Disjoint (tsupport φ) ((actualHingePlane R n h).triangle.embed '' solid 2) := by
  apply Set.disjoint_left.mpr
  intro x hx ht
  apply drop
  intro e he
  have H (b : Bool) : closedBall (R.cell n ((R.face n).occurrence (.inl (e.1,b))).1).S.base
      (R.cell n ((R.face n).occurrence (.inl (e.1,b))).1).S.h⊆ball c r :=
    original_affine_cell_retained_by_inner_ball c x s r a margin _ (shape _) (inside hx)
      (original_actual_star_triangle_inside_incident_pair_balls R n h e he x ht b)
  exact ⟨H true,H false⟩

theorem original_restricted_star_exact_physical_vertices (K : Q n→Prop)
    (t : (R.face n).RetainedPair K) (i : TriangleLabel)
    (h : {h : H n // OriginalFullStarRetained R n K h})
    (label : originalRestrictedStarLabel R n K t i=some h) :
    ∃ σ : Equiv.Perm (Option (Fin 2)),∀ j,
      (((R.registry n).A t.1).facet.triangleProperParam i).vertex j=
        (actualHingePlane R n h.1).triangle.vertex (σ j) := by
  classical
  unfold originalRestrictedStarLabel at label
  split at label
  · have V := congrArg Subtype.val (Option.some.inj label)
    refine ⟨(R.registry n).perm (t.1,i),?_⟩
    intro j
    rw [←V]
    exact (R.registry n).physical_vertices (t.1,i) j
  · contradiction

theorem original_restricted_halo_incidence_outside_support
    (c : Coord) (s r a : ℝ) (margin : s+2*a≤r) (shape : ∀ q,(R.cell n q).S.h≤a)
    (φ : Coord→ℝ) (inside : tsupport φ⊆ball c s)
    (t : (R.face n).RetainedPair (fun q=>closedBall (R.cell n q).S.base (R.cell n q).S.h⊆ball c r))
    (i : TriangleLabel)
    (noneLabel : originalRestrictedStarLabel R n (fun q=>closedBall (R.cell n q).S.base (R.cell n q).S.h⊆ball c r)
      t i=none) :
    Disjoint (tsupport φ) ((((R.registry n).A t.1).facet.triangleProperParam i).embed '' solid 2) := by
  classical
  unfold originalRestrictedStarLabel at noneLabel
  split at noneLabel
  · contradiction
  · rename_i drop
    have W := original_dropped_full_star_off_whole_test R n ((R.registry n).hinge (t.1,i)) c s r a margin
      shape φ inside drop
    rw [(((R.registry n).A t.1).facet.triangleProperParam i).original_same_physical_vertices_image
      (actualHingePlane R n ((R.registry n).hinge (t.1,i))).triangle ((R.registry n).perm (t.1,i))
      ((R.registry n).physical_vertices (t.1,i))]
    exact W

#print axioms original_actual_star_triangle_inside_incident_pair_balls
#print axioms original_dropped_full_star_off_whole_test
#print axioms original_restricted_star_exact_physical_vertices
#print axioms original_restricted_halo_incidence_outside_support
end
end SAQG.Sections.Gravity.ReggeInterpolation
