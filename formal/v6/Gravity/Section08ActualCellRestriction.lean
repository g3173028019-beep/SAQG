import Gravity.Section08ActualSupportCollar

/-! Literal finite cell restriction. A tetrahedral occurrence survives
as paired precisely when its two original cells are retained; every
other retained occurrence is a real exposed face of the restricted
mesh. No closure of halo hinge walks is needed for these incidence
data. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory Metric AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2200000

variable {Q T E : Type} {cell : Q→SpacelikeCell4} {A : T→AdjacentSpacelikeFacet}

def MeshFaceIncidences.RetainedPair (M : MeshFaceIncidences Q T E cell A) (K : Q→Prop) :=
  {t : T // K (M.occurrence (.inl (t,true))).1 ∧ K (M.occurrence (.inl (t,false))).1}

def MeshFaceIncidences.RetainedExposed (M : MeshFaceIncidences Q T E cell A) (K : Q→Prop) :=
  {o : (T×Bool)⊕E // K (M.occurrence o).1 ∧
    ∀ t b,o=.inl (t,b)→¬(K (M.occurrence (.inl (t,true))).1 ∧ K (M.occurrence (.inl (t,false))).1)}

def MeshFaceIncidences.restrictionOccurrenceMap (M : MeshFaceIncidences Q T E cell A) (K : Q→Prop) :
    ((M.RetainedPair K×Bool)⊕M.RetainedExposed K)→({q : Q // K q}×Vtx)
  | .inl (t,b) =>
    (⟨(M.occurrence (.inl (t.1,b))).1,by cases b; exact t.2.2; exact t.2.1⟩,
      (M.occurrence (.inl (t.1,b))).2)
  | .inr e => (⟨(M.occurrence e.1).1,e.2.1⟩,(M.occurrence e.1).2)

theorem MeshFaceIncidences.restrictionOccurrenceMap_bijective
    (M : MeshFaceIncidences Q T E cell A) (K : Q→Prop) :
    Function.Bijective (M.restrictionOccurrenceMap K) := by
  classical
  let orig : ((M.RetainedPair K×Bool)⊕M.RetainedExposed K)→(T×Bool)⊕E
  | .inl (t,b) => .inl (t.1,b)
  | .inr e => e.1
  have source (s : ((M.RetainedPair K×Bool)⊕M.RetainedExposed K)) :
      ((M.restrictionOccurrenceMap K s).1.1,(M.restrictionOccurrenceMap K s).2)=M.occurrence (orig s) := by
    rcases s with ⟨t,b⟩ | e <;> rfl
  constructor
  · intro u v eq
    have f : orig u=orig v := by
      apply M.occurrence.injective
      rw [←source u,←source v,eq]
    rcases u with ⟨t,b⟩ | e <;> rcases v with ⟨s,c⟩ | q
    · change Sum.inl (t.1,b)=Sum.inl (s.1,c) at f
      obtain ⟨x,y⟩ := Prod.mk.inj (Sum.inl.inj f)
      exact congrArg Sum.inl (Prod.ext (Subtype.ext x) y)
    · exact (q.2.2 t.1 b f.symm t.2).elim
    · exact (e.2.2 s.1 c f s.2).elim
    · exact congrArg Sum.inr (Subtype.ext f)
  · rintro ⟨⟨q,hq⟩,v⟩
    let f := M.occurrence.symm (q,v)
    have h : M.occurrence f=(q,v) := M.occurrence.apply_symm_apply _
    have U (s : ((M.RetainedPair K×Bool)⊕M.RetainedExposed K)) (hs : orig s=f) :
        M.restrictionOccurrenceMap K s=(⟨q,hq⟩,v) := by
      have Z := source s
      rw [hs,h] at Z
      exact Prod.ext (Subtype.ext (congrArg (Prod.fst : Q×Vtx→Q) Z)) (congrArg (Prod.snd : Q×Vtx→Vtx) Z)
    cases hf : f with
    | inr e =>
      have k : K (M.occurrence (.inr e)).1 := by rw [←hf,h]; exact hq
      exact ⟨.inr ⟨.inr e,k,fun _ _ he=>by cases he⟩,U _ hf.symm⟩
    | inl a =>
      rcases a with ⟨t,b⟩
      have k : K (M.occurrence (.inl (t,b))).1 := by rw [←hf,h]; exact hq
      by_cases kBoth : K (M.occurrence (.inl (t,true))).1 ∧ K (M.occurrence (.inl (t,false))).1
      · exact ⟨.inl (⟨t,kBoth⟩,b),U _ hf.symm⟩
      · have boundary : ∀ t' b',(Sum.inl (t,b) : (T×Bool)⊕E)=Sum.inl (t',b')→
            ¬(K (M.occurrence (.inl (t',true))).1 ∧ K (M.occurrence (.inl (t',false))).1) := by
          intro t' b' ht
          have he : t=t' := congrArg Prod.fst (Sum.inl.inj ht)
          subst t'
          exact kBoth
        exact ⟨.inr ⟨.inl (t,b),k,boundary⟩,U _ hf.symm⟩

def MeshFaceIncidences.restrictCells (M : MeshFaceIncidences Q T E cell A) (K : Q→Prop) :
    MeshFaceIncidences {q : Q // K q} (M.RetainedPair K) (M.RetainedExposed K)
      (fun q=>cell q.1) (fun t=>A t.1) where
  occurrence := Equiv.ofBijective (M.restrictionOccurrenceMap K) (M.restrictionOccurrenceMap_bijective K)
  interior t := M.interior t.1

theorem MeshFaceIncidences.original_restricted_boundary_outside_support
    (M : MeshFaceIncidences Q T E cell A) (c : Coord) (s r a : ℝ) (margin : s+2*a≤r)
    (shape : ∀ q,(cell q).S.h≤a) (φ : Coord→ℝ) (inside : tsupport φ⊆ball c s)
    (exterior : ∀ e : E,Disjoint (tsupport φ)
      (((cell (M.occurrence (.inr e)).1).S.boundaryProperParam (M.occurrence (.inr e)).2).embed '' solid 3))
    (e : M.RetainedExposed (fun q=>closedBall (cell q).S.base (cell q).S.h⊆ball c r)) :
    Disjoint (tsupport φ)
      (((cell (M.occurrence e.1).1).S.boundaryProperParam (M.occurrence e.1).2).embed '' solid 3) := by
  let K := fun q=>closedBall (cell q).S.base (cell q).S.h⊆ball c r
  let o := e.1
  have keep : K (M.occurrence o).1 := e.2.1
  change Disjoint (tsupport φ)
    (((cell (M.occurrence o).1).S.boundaryProperParam (M.occurrence o).2).embed '' solid 3)
  cases E : o with
  | inr f => exact exterior f
  | inl d =>
    rcases d with ⟨t,b⟩
    have I := M.interior t
    have no := e.2.2 t b E
    cases b with
    | false =>
      have keep_past : K (M.occurrence (.inl (t,false))).1 := E ▸ keep
      have drop_future : ¬K (M.occurrence (.inl (t,true))).1 := fun h=>no ⟨h,keep_past⟩
      have f := original_whole_face_outside_test_for_dropped_cell (cell (M.occurrence (.inl (t,true))).1).S
        (M.occurrence (.inl (t,true))).2 c s r a margin (shape _) φ inside drop_future
      rw [((cell _).S.boundaryProperParam _).original_same_physical_vertices_image (A t).facet.toProperParam
        I.future_perm I.future_vertices,
        ←((cell _).S.boundaryProperParam _).original_same_physical_vertices_image (A t).facet.toProperParam
          I.past_perm I.past_vertices] at f
      exact f
    | true =>
      have keep_future : K (M.occurrence (.inl (t,true))).1 := E ▸ keep
      have drop_past : ¬K (M.occurrence (.inl (t,false))).1 := fun h=>no ⟨keep_future,h⟩
      have f := original_whole_face_outside_test_for_dropped_cell (cell (M.occurrence (.inl (t,false))).1).S
        (M.occurrence (.inl (t,false))).2 c s r a margin (shape _) φ inside drop_past
      rw [((cell _).S.boundaryProperParam _).original_same_physical_vertices_image (A t).facet.toProperParam
        I.past_perm I.past_vertices,
        ←((cell _).S.boundaryProperParam _).original_same_physical_vertices_image (A t).facet.toProperParam
          I.future_perm I.future_vertices] at f
      exact f

#print axioms MeshFaceIncidences.restrictionOccurrenceMap_bijective
#print axioms MeshFaceIncidences.restrictCells
#print axioms MeshFaceIncidences.original_restricted_boundary_outside_support
end
end SAQG.Sections.Gravity.ReggeInterpolation
