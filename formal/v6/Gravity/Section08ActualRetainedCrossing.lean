import Gravity.Section08ActualRetainedStars

/-! A complete retained local star is the original registered closed
walk. In particular the unchanged signed linear crossing coefficient
is derived from the true inherited finite incidences. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory Metric AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000

variable {Q T E H : ℕ→Type} (R : PhysicalFiniteRefinement Q T E H) (n : ℕ)

theorem originalRestrictedStarLabel_eq_some (K : Q n→Prop)
    (t : (R.face n).RetainedPair K) (i : TriangleLabel)
    (h : {h : H n // OriginalFullStarRetained R n K h}) :
    originalRestrictedStarLabel R n K t i=some h ↔ (R.registry n).hinge (t.1,i)=h.1 := by
  classical
  unfold originalRestrictedStarLabel
  split
  · exact ⟨fun e=>congrArg Subtype.val (Option.some.inj e),
      fun e=>congrArg some (Subtype.ext e)⟩
  · rename_i miss
    constructor
    · intro no
      contradiction
    · intro e
      exact (miss (e.symm ▸ h.2)).elim

theorem original_restricted_active_crossing_is_original_defect (K : Q n→Prop)
    [Fintype (T n)] [DecidableEq (H n)] [Fintype ((R.face n).RetainedPair K)]
    (p : Coord→EdgeMetric Coord) (h : {h : H n // OriginalFullStarRetained R n K h}) :
    activeLocalCrossing (fun t : (R.face n).RetainedPair K=>(R.registry n).A t.1)
      (originalRestrictedStarLabel R n K)
      (fun t i=>((R.registry n).incidence (t.1,i)).side) p h=(R.registry n).defect p h.1 := by
  classical
  let D := R.registry n
  let M := R.face n
  let H (t : T n) : Prop :=
    K (M.occurrence (.inl (t,true))).1 ∧ K (M.occurrence (.inl (t,false))).1
  let x (t : T n) : ℝ := ∑ i : TriangleLabel,
    if D.hinge (t,i)=h.1 then (D.incidence (t,i)).transition p else 0
  rw [activeLocalCrossing,D.defect_sum]
  congr 1
  have summand (t : M.RetainedPair K) :
      (∑ i : TriangleLabel,if originalRestrictedStarLabel R n K t i=some h then
        SAQG.Sections.Gravity.crossingGluing (1/2) (D.incidence (t.1,i)).side
          ((D.A t.1).incidenceJet p (D.incidence (t.1,i)).side i (D.A t.1).future)
          ((D.A t.1).incidenceJet p (D.incidence (t.1,i)).side i (D.A t.1).past) else 0)=x t.1 := by
    unfold x
    apply Finset.sum_congr rfl
    intro i _
    have A : (D.incidence (t.1,i)).A=D.A t.1 := rfl
    have I : (D.incidence (t.1,i)).i=i := rfl
    have W := (D.incidence (t.1,i)).transition_eq_registered p
    rw [A,I] at W
    rw [←W]
    by_cases c : D.hinge (t.1,i)=h.1
    · rw [ite_eq_left ((originalRestrictedStarLabel_eq_some R n K t i h).mpr c),ite_eq_left c]
    · rw [ite_eq_right (fun e=>c ((originalRestrictedStarLabel_eq_some R n K t i h).mp e)),ite_eq_right c]
  change (∑ t : M.RetainedPair K,∑ i : TriangleLabel,if originalRestrictedStarLabel R n K t i=some h then
      SAQG.Sections.Gravity.crossingGluing (1/2) (D.incidence (t.1,i)).side
        ((D.A t.1).incidenceJet p (D.incidence (t.1,i)).side i (D.A t.1).future)
        ((D.A t.1).incidenceJet p (D.incidence (t.1,i)).side i (D.A t.1).past) else 0)=_
  simp_rw [summand]
  let ι : M.RetainedPair K ↪ T n := ⟨fun t=>t.1,fun _ _ e=>Subtype.ext e⟩
  have fm : (Finset.univ : Finset (M.RetainedPair K)).map ι=Finset.univ.filter H := by
    ext t
    rw [Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨u,_,eu⟩
      have v : u.1=t := eu
      exact ⟨Finset.mem_univ _,v ▸ u.2⟩
    · rintro ⟨_,v⟩
      exact ⟨⟨t,v⟩,Finset.mem_univ _,rfl⟩
  have Eq : (∑ t : M.RetainedPair K,x t.1)=(∑ t ∈ (Finset.univ : Finset (T n)).filter H,x t) := by
    rw [←fm,Finset.sum_map]
    rfl
  rw [Eq]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro t _ ht
  unfold x
  apply Finset.sum_eq_zero
  intro i _
  apply ite_eq_right
  intro eq
  have y : (t,i)∈D.walk h.1 := (D.covers h.1 _).mpr eq
  exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2 _ y⟩)

#print axioms originalRestrictedStarLabel_eq_some
#print axioms original_restricted_active_crossing_is_original_defect
end
end SAQG.Sections.Gravity.ReggeInterpolation
