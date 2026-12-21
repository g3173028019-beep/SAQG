import Causal.ActualBoundaryExchange
import Causal.BipyramidChronology

/-! Source §12.2, 3450–3468 and wedge:cut: two real consecutive
bipyramid registrations and their direct comparator share a literal
inserted cut and the actual tilted support clock. No identification of
boundary Hessians of the distinct moves is asserted here. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 3100000

inductive ActualChronologicalSpan
  | first | second | direct
  deriving DecidableEq, Fintype

def chronOld : ActualChronologicalSpan→ℚ
  | .first | .direct => 1
  | .second => 2
def chronNew : ActualChronologicalSpan→ℚ
  | .first => 2
  | .second | .direct => 3

def chronPoint (s : ActualChronologicalSpan) : TentVertex→ℚ×ℚ×ℚ×ℚ
  | .old => (chronOld s,0,0,0)
  | .new => (chronNew s,0,0,0)
  | .shell i => obliqueReferencePoint ℚ (.shell i)

def chronSq (s : ActualChronologicalSpan) (i j : TentVertex) : ℚ :=
  let u := chronPoint s i
  let v := chronPoint s j
  let d := (u.1-v.1,u.2.1-v.2.1,u.2.2.1-v.2.2.1,u.2.2.2-v.2.2.2)
  referenceMetric d d

private def chronDelta (s : ActualChronologicalSpan) (i j : TentVertex) : ℚ :=
  chronSq s i j-referenceSquared ℚ i j

def chronOffsetRat (s : ActualChronologicalSpan) : Fin 11→ℚ :=
  ![chronDelta s .old .new,
    chronDelta s .old (.shell .E₁),chronDelta s .old (.shell .E₂),chronDelta s .old (.shell .E₃),
    chronDelta s .old (.shell .U),chronDelta s .old (.shell .V),
    chronDelta s .new (.shell .E₁),chronDelta s .new (.shell .E₂),chronDelta s .new (.shell .E₃),
    chronDelta s .new (.shell .U),chronDelta s .new (.shell .V)]

def chronReference (s : ActualChronologicalSpan) : NorthLengthVariation :=
  fun i => (chronOffsetRat s i:ℝ)

private def chronChangeRat (s : ActualChronologicalSpan) : TentVertex→TentVertex→ℚ
  | .old,.new | .new,.old => chronOffsetRat s 0
  | .old,.shell i | .shell i,.old => chronOffsetRat s (oldLengthSlot i)
  | .new,.shell i | .shell i,.new => chronOffsetRat s (newLengthSlot i)
  | _,_ => 0

local instance : Fintype TentVertex :=
  Fintype.ofList [.old,.new,.shell .E₁,.shell .E₂,.shell .E₃,.shell .U,.shell .V]
    (by intro i; cases i with
        | old => decide
        | new => decide
        | shell l => cases l <;> decide)

private theorem chronometric_rat_table :
    ∀ (s : ActualChronologicalSpan) (i j : TentVertex),
      referenceSquared ℚ i j+chronChangeRat s i j=chronSq s i j := by
  decide +kernel

private theorem exact_chronometric_rat_read (s : ActualChronologicalSpan) (i j : TentVertex) :
    referenceSquared ℚ i j+chronChangeRat s i j=chronSq s i j :=
  chronometric_rat_table s i j

theorem exact_chronometric_length_read (s : ActualChronologicalSpan) (i j : TentVertex) :
    referenceVaried (chronReference s) i j=(chronSq s i j:ℝ) := by
  have C : northLengthChange (chronReference s) i j=(chronChangeRat s i j:ℝ) := by
    cases i <;> cases j <;> rfl
  unfold referenceVaried
  rw [C,← Rat.cast_add,exact_chronometric_rat_read]

theorem actual_first_chronological_reference :
    chronReference .first=0 := by
  funext i
  have E : ∀ j : Fin 11, chronOffsetRat .first j=0 := by decide +kernel
  simp only [chronReference,E,Rat.cast_zero,Pi.zero_apply]

def ChronologicalCutLabel := Option Link

def cutPointOld (s : ActualChronologicalSpan) : ChronologicalCutLabel→ℚ×ℚ×ℚ×ℚ
  | none => chronPoint s .old
  | some i => chronPoint s (.shell i)
def cutPointNew (s : ActualChronologicalSpan) : ChronologicalCutLabel→ℚ×ℚ×ℚ×ℚ
  | none => chronPoint s .new
  | some i => chronPoint s (.shell i)

theorem actual_inserted_cut_is_literal_common :
    cutPointNew .first=cutPointOld .second := by
  funext i
  cases i <;> rfl
theorem actual_outer_cuts_match_direct :
    cutPointOld .first=cutPointOld .direct ∧ cutPointNew .second=cutPointNew .direct := by
  constructor <;> funext i <;> cases i <;> rfl

theorem exact_actual_inserted_cut_leg_lengths (i : Link) :
    referenceVaried (chronReference .first) .new (.shell i) =
    referenceVaried (chronReference .second) .old (.shell i) := by
  rw [exact_chronometric_length_read,exact_chronometric_length_read]
  rfl

theorem concrete_chronological_order :
    chronOld .first<chronNew .first ∧ chronNew .first=chronOld .second ∧
    chronOld .second<chronNew .second := by decide +kernel

theorem chronological_rat_exterior_tangent_strict :
    ∀ (s : ActualChronologicalSpan) (h : RegisteredOpenHinge),
      0<registeredExteriorTangentDetOf (chronSq s) h := by decide +kernel

theorem chronological_rat_exterior_wedge_strict :
    ∀ (s : ActualChronologicalSpan) (h : RegisteredOpenHinge) (c : Bool×Fin 3),
      c∈hingeCells h.hinge → ExteriorGramStrictOf (chronSq s) h c := by
  decide +kernel

private theorem chronological_exterior_gram_read (s : ActualChronologicalSpan)
    (h : RegisteredOpenHinge) (i j : TentVertex) :
    registeredExteriorGram (chronReference s) h i j=((registeredExteriorGramOf (K:=ℚ) (chronSq s) h i j : ℚ):ℝ) := by
  unfold registeredExteriorGram registeredExteriorGramOf
  dsimp only
  simp only [exact_chronometric_length_read]
  push_cast
  rfl

theorem actual_chronological_exterior_branch (s : ActualChronologicalSpan) :
    ExteriorBranchAt (chronReference s) := by
  intro h
  constructor
  · have E : registeredExteriorTangentDet (chronReference s) h =
        ((registeredExteriorTangentDetOf (K:=ℚ) (chronSq s) h : ℚ):ℝ) := by
      unfold registeredExteriorTangentDet registeredExteriorTangentDetOf
      dsimp only
      simp only [exact_chronometric_length_read]
      push_cast
      rfl
    rw [E]
    exact_mod_cast chronological_rat_exterior_tangent_strict s h
  · intro c hc
    obtain ⟨U,V,G⟩ := chronological_rat_exterior_wedge_strict s h c hc
    change 0<registeredExteriorGram (chronReference s) h h.ray0 h.ray0 ∧
      0<registeredExteriorGram (chronReference s) h (h.ray1 c) (h.ray1 c) ∧
      0<(registeredExteriorGram (chronReference s) h h.ray0 (h.ray1 c))^2-
        registeredExteriorGram (chronReference s) h h.ray0 h.ray0*
        registeredExteriorGram (chronReference s) h (h.ray1 c) (h.ray1 c)
    simp only [chronological_exterior_gram_read]
    exact ⟨by exact_mod_cast U,by exact_mod_cast V,by exact_mod_cast G⟩

theorem exact_chronological_projected_pole_rat (s : ActualChronologicalSpan) (i j : Link) :
    poleGramOf (chronSq s) i j=rationalPoleGram i j := by
  cases s <;> cases i <;> cases j <;> decide +kernel

theorem exact_chronological_projected_pole (s : ActualChronologicalSpan) (i j : Link) :
    registeredPoleGram (chronReference s) i j=registeredPoleGram 0 i j := by
  rw [registered_pole_gram_starts_at_rational,← exact_chronological_projected_pole_rat s i j]
  unfold registeredPoleGram poleGramOf poleApexOf
  simp only [exact_chronometric_length_read]
  push_cast
  rfl

theorem exact_chronological_projected_star (s : ActualChronologicalSpan) (h i j : Link) :
    registeredStarGram (chronReference s) h i j=registeredStarGram 0 h i j := by
  simp only [registeredStarGram,starGramOf,exact_chronological_projected_pole]

theorem actual_chronological_closed_branch (s : ActualChronologicalSpan) :
    ClosedBranchAt (chronReference s) := by
  have A : 0<referenceVaried (chronReference s) .old .new := by
    rw [exact_chronometric_length_read]
    exact_mod_cast (show 0<chronSq s .old .new by cases s <;> decide +kernel)
  refine ⟨⟨A,?_⟩,?_⟩
  · intro h
    simp only [eqRaySq,eqPoleSq,eqGap,eqCross,exact_chronological_projected_star,exact_chronological_projected_pole]
    exact (actual_closed_reference_branch.1.2 h)
  · intro b
    simp only [polarRayU,polarRayV,polarGap,polarCross,exact_chronological_projected_star,exact_chronological_projected_pole]
    exact actual_closed_reference_branch.2 b

theorem exact_chronological_closed_defects_zero (s : ActualChronologicalSpan) (h : ClosedHingeIndex) :
    closedDefect (chronReference s) h=0 := by
  have E : closedDefect (chronReference s) h=closedDefect 0 h := by
    cases h <;>
      simp only [closedDefect,polarDefect,polarTurn,polarRayU,polarRayV,polarCross,
        eqDefect,eqTurn,eqRaySq,eqPoleSq,eqCross,exact_chronological_projected_star]
  rw [E,actual_closed_defects_reference_zero]

def chronologicalCartesianTilt : ℝ×ℝ×ℝ := (1,5/√3,3)

theorem actual_chronological_support_clock (c : Bool) (k : Fin 3) :
    SAQG.Causal.supportClock chronologicalCartesianTilt (c,k)=(referenceFaceSlope c k:ℝ) := by
  cases c <;> fin_cases k <;>
    norm_num [SAQG.Causal.supportClock,SAQG.Causal.supportNumerator,chronologicalCartesianTilt,
      SAQG.Causal.equatorXY,equatorialVertex,SAQG.Causal.polarOrientation,referenceFaceSlope]

theorem actual_common_cap_clock_margin (c : Bool) (k : Fin 3) (p : ℝ) (h₁ : 1≤p) (h₃ : p≤3) :
    0<100+p*SAQG.Causal.supportClock chronologicalCartesianTilt (c,k) := by
  rw [actual_chronological_support_clock]
  cases c <;> fin_cases k <;> norm_num [referenceFaceSlope] <;> linarith

theorem actual_common_clock_crosses_caps (c : Bool) (k : Fin 3) (p t s : ℝ)
    (r : ℝ×ℝ×ℝ) (h₁ : 1≤p) (h₃ : p≤3) (hs : 0<s) :
    SAQG.Causal.capPlaneError 1 p t c k r <
      SAQG.Causal.capPlaneError 1 p (t+s*100) c k (SAQG.Causal.directionPoint r chronologicalCartesianTilt s) := by
  apply SAQG.Causal.cap_plane_future_crossing_margin _ _ _ _ _ _ _ _ _ hs
  simpa only [one_mul,SAQG.Causal.supportClock] using actual_common_cap_clock_margin c k p h₁ h₃

#print axioms actual_inserted_cut_is_literal_common
#print axioms actual_chronological_exterior_branch
#print axioms exact_chronological_closed_defects_zero
#print axioms actual_common_clock_crosses_caps
end
end SAQG.Causal.FacetTransport
