import Gravity.Section08OrientedSharedFacePath
import Gravity.Section08ConormalOrientationPath

/-! The actual dependent incidence path uses the original registered
normal-plane anchor. Continuous true conormals transport the computed
side, and continuous ray coordinates transport the ordered wedge
sign, rather than treating either as a supplied endpoint equality. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes SAQG.Sections.Gravity
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

variable {T H : Type} (D : PhysicalDevelopedRegistry T H) (keep : T→Prop)

structure ActualOrientedClosedStarPath
    (A : ℝ→{t : T // keep t}→AdjacentSpacelikeFacet) (Ψ : ℝ→Coord→Coord) where
  vertices : ∀ s t i,(A s t).facet.toProperParam.vertex i=
    Ψ s ((D.A t.1).facet.toProperParam.vertex i)
  initial : ∀ t,(A 0 t).facet=(D.A t.1).facet
  tangent : ∀ t,ContinuousOn (fun s=>(A s t).facet.tangent) (Icc (0:ℝ) 1)

variable {D keep}
variable {A : ℝ→{t : T // keep t}→AdjacentSpacelikeFacet} {Ψ : ℝ→Coord→Coord}

def ActualOrientedClosedStarPath.incidence
    (P : ActualOrientedClosedStarPath D keep A Ψ)
    (h : H) (retained : ∀ e∈D.walk h,keep e.1)
    (l : Fin (D.walk h).length) (s : ℝ) :
    PlaneIncidence (actual_charted_closed_star_plane D keep (A s) h retained) :=
  actual_charted_closed_star_incidence D keep (A s) (Ψ s) (P.vertices s) h retained l

theorem ActualOrientedClosedStarPath.initial_axis
    (P : ActualOrientedClosedStarPath D keep A Ψ)
    (h : H) (retained : ∀ e∈D.walk h,keep e.1) (l : Fin (D.walk h).length) :
    ((actual_charted_closed_star_plane D keep (A 0) h retained).coordinate
      (P.incidence h retained l 0).conormal).axis=
      ((physicalAnchor D.A (D.ref h)).coordinate (D.indexedIncidence h l).conormal).axis := by
  let r := actual_reference_face_kept_in_closed_star D keep h retained
  let e := actual_charted_closed_star_entry D keep h retained l
  have E := D.indexedIncidence_facet_label h l
  change flatPair ((A 0 r).facet.triangleConormal (D.ref h).2)
    ((A 0 e.1).facet.triangleConormal e.2)=
    flatPair ((D.A (D.ref h).1).facet.triangleConormal (D.ref h).2)
      ((D.indexedIncidence h l).A.facet.triangleConormal (D.indexedIncidence h l).i)
  rw [P.initial r,P.initial e.1,E.1,E.2]
  rfl

theorem ActualOrientedClosedStarPath.side_preserved
    (P : ActualOrientedClosedStarPath D keep A Ψ)
    (h : H) (retained : ∀ e∈D.walk h,keep e.1) (l : Fin (D.walk h).length)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    (P.incidence h retained l s).side=(D.indexedIncidence h l).side := by
  let r := actual_reference_face_kept_in_closed_star D keep h retained
  let e := actual_charted_closed_star_entry D keep h retained l
  have H := actual_incidence_axis_sign_stays (fun s=>A s r) (D.ref h).2
    (P.incidence h retained l) e.2 (fun _ _=>rfl) (P.tangent r) (P.tangent e.1) hs
  have init : (P.incidence h retained l 0).side=(D.indexedIncidence h l).side := by
    unfold PlaneIncidence.side
    rw [P.initial_axis h retained l]
  exact H.trans init

theorem ActualOrientedClosedStarPath.initial_ray
    (P : ActualOrientedClosedStarPath D keep A Ψ)
    (h : H) (retained : ∀ e∈D.walk h,keep e.1) (l : Fin (D.walk h).length) :
    (P.incidence h retained l 0).ray=(D.indexedIncidence h l).ray := by
  let r := actual_reference_face_kept_in_closed_star D keep h retained
  let e := actual_charted_closed_star_entry D keep h retained l
  have E := D.indexedIncidence_facet_label h l
  have n : (A 0 r).normal=(D.A (D.ref h).1).normal := by
    rw [AdjacentSpacelikeFacet.normal_from_edge_gram,AdjacentSpacelikeFacet.normal_from_edge_gram,P.initial r]
    rfl
  have Z : (P.incidence h retained l 0).axis=(D.indexedIncidence h l).axis := by
    unfold PlaneIncidence.axis
    rw [P.side_preserved h retained l (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
    congr 1
    change (A 0 e.1).facet.triangleConormal e.2=
      (D.indexedIncidence h l).A.facet.triangleConormal (D.indexedIncidence h l).i
    rw [P.initial e.1,E.1,E.2]
    rfl
  unfold PlaneIncidence.ray
  rw [Z]
  change (⟨-flatPair (A 0 r).normal _,flatPair ((A 0 r).facet.triangleConormal (D.ref h).2) _⟩ : NVec ℝ)=_
  rw [n,P.initial r]
  rfl

theorem ActualOrientedClosedStarPath.ray_continuity
    (P : ActualOrientedClosedStarPath D keep A Ψ)
    (h : H) (retained : ∀ e∈D.walk h,keep e.1) (l : Fin (D.walk h).length) :
    ContinuousOn (fun s=>(P.incidence h retained l s).ray.time) (Icc (0:ℝ) 1) ∧
      ContinuousOn (fun s=>(P.incidence h retained l s).ray.axis) (Icc (0:ℝ) 1) :=
  actual_incidence_ray_coordinates_continuousOn
    (fun s=>A s (actual_reference_face_kept_in_closed_star D keep h retained)) (D.ref h).2
    (P.incidence h retained l) (actual_charted_closed_star_entry D keep h retained l).2
    (fun _ _=>rfl) (P.tangent _) (P.tangent _)

theorem ActualOrientedClosedStarPath.strict_wedge_sign_preserved
    (P : ActualOrientedClosedStarPath D keep A Ψ)
    (h : H) (retained : ∀ e∈D.walk h,keep e.1) (l : Fin (D.walk h).length)
    (strict : ∀ s∈Icc (0:ℝ) 1,SignedGramAngle.orientedArea (P.incidence h retained l s).ray
      (P.incidence h retained (finRotate _ l) s).ray≠0)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    let orig := SignedGramAngle.orientedArea (D.indexedIncidence h l).ray (D.indexedIncidence h (finRotate _ l)).ray
    let act := SignedGramAngle.orientedArea (P.incidence h retained l s).ray (P.incidence h retained (finRotate _ l) s).ray
    (0<act↔0<orig) ∧ (act<0↔orig<0) := by
  obtain ⟨ut,ua⟩ := P.ray_continuity h retained l
  obtain ⟨vt,va⟩ := P.ray_continuity h retained (finRotate _ l)
  have E := actual_oriented_ray_wedge_sign_persists (fun t=>(P.incidence h retained l t).ray)
    (fun t=>(P.incidence h retained (finRotate _ l) t).ray) ut ua vt va strict hs
  simpa only [P.initial_ray] using E

theorem ActualOrientedClosedStarPath.actual_closed_cycle
    (P : ActualOrientedClosedStarPath D keep A Ψ)
    (h : H) (retained : ∀ e∈D.walk h,keep e.1)
    (cell : ℝ→AffineCell→AffineCell)
    (future : ∀ s∈Icc (0:ℝ) 1,∀ t,(A s t).future=cell s (D.A t.1).future)
    (past : ∀ s∈Icc (0:ℝ) 1,∀ t,(A s t).past=cell s (D.A t.1).past)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    ∀ l,(P.incidence h retained l s).after=(P.incidence h retained (finRotate _ l) s).before :=
  actual_charted_closed_star_matches D keep (A s) (Ψ s) (P.vertices s) (cell s) (future s hs) (past s hs)
    h retained (fun i=>P.side_preserved h retained i hs)

#print axioms ActualOrientedClosedStarPath.side_preserved
#print axioms ActualOrientedClosedStarPath.strict_wedge_sign_preserved
#print axioms ActualOrientedClosedStarPath.actual_closed_cycle
end
end SAQG.Sections.Gravity.ReggeInterpolation
