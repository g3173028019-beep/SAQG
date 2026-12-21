import Gravity.ReggeIntrinsicLengthJet
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The actual stored physical mesh walk, not an independent array of
cells, provides the finite index and cyclic permutation underlying the
computed intrinsic geodesic-length defect. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

theorem PhysicalCellWalk.before_head {E : Type} {before after : E→AffineCell}
    {es : List E} {c d : AffineCell} (w : PhysicalCellWalk before after c es d)
    (h : 0<es.length) : before es[0]=c := by
  cases w with
  | nil _ => simp at h
  | cons e _ => rfl

theorem PhysicalCellWalk.eq_of_nil {E : Type} {before after : E→AffineCell}
    {c d : AffineCell} (w : PhysicalCellWalk before after c [] d) : c=d := by
  cases w
  rfl

theorem PhysicalCellWalk.after_at_last {E : Type} {before after : E→AffineCell}
    {es : List E} {c d : AffineCell} (w : PhysicalCellWalk before after c es d)
    (i : ℕ) (hi : i<es.length) (hl : i+1=es.length) : after es[i]=d := by
  induction w generalizing i with
  | nil _ => simp at hi
  | @cons e tail d w ih =>
    cases i with
    | zero =>
      have he : tail=[] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
      have w₀ : PhysicalCellWalk before after (after e) [] d := he ▸ w
      exact w₀.eq_of_nil
    | succ i =>
      have hs : i<tail.length := by simpa using hi
      have ht : i+1=tail.length := by simp only [List.length_cons] at hl; omega
      simpa only [List.getElem_cons_succ] using ih i hs ht

theorem PhysicalCellWalk.after_eq_before_succ {E : Type} {before after : E→AffineCell}
    {es : List E} {c d : AffineCell} (w : PhysicalCellWalk before after c es d)
    (i : ℕ) (hi : i+1<es.length) :
    after (es[i]'(by omega))=before es[i+1] := by
  induction w generalizing i with
  | nil _ => simp at hi
  | @cons e tail d w ih =>
    cases i with
    | zero =>
      have h : 0<tail.length := by simpa using hi
      exact (w.before_head h).symm
    | succ i =>
      have hs : i+1<tail.length := by simpa using hi
      simpa only [List.getElem_cons_succ] using ih i hs

theorem PhysicalCellWalk.after_rotate {E : Type} {before after : E→AffineCell}
    {es : List E} {c : AffineCell} (w : PhysicalCellWalk before after c es c)
    (i : Fin es.length) : after es[i.val]=before es[(finRotate es.length i).val] := by
  cases es with
  | nil => exact Fin.elim0 i
  | cons e tail =>
    change after (e::tail)[i.val]=before (e::tail)[(finRotate (tail.length+1) i).val]
    by_cases h : i=Fin.last tail.length
    · subst i
      have he := w.after_at_last (Fin.last tail.length).val (Fin.last tail.length).isLt rfl
      have hh := w.before_head (by simp)
      have hr := congrArg (fun j : Fin (tail.length+1) => before (e::tail)[j.val]) finRotate_last
      exact he.trans (hh.symm.trans hr.symm)
    · have he := coe_finRotate_of_ne_last h
      have hi : i.val+1<(e::tail).length := by rw [←he]; exact (finRotate _ i).isLt
      have hh : finRotate (tail.length+1) i=⟨i.val+1,hi⟩ := Fin.ext he
      exact (w.after_eq_before_succ i.val hi).trans
        (congrArg (fun j : Fin (tail.length+1) => before (e::tail)[j.val]) hh).symm

variable {T H : Type}

def PhysicalDevelopedRegistry.indexedIncidence (R : PhysicalDevelopedRegistry T H) (h : H)
    (i : Fin (R.walk h).length) : PlaneIncidence (physicalAnchor R.A (R.ref h)) :=
  let e := (R.walk h)[i.val]
  have he : R.hinge e=h := (R.covers h e).mp (List.getElem_mem i.isLt)
  (congrArg (fun k => physicalAnchor R.A (R.ref k)) he) ▸ R.incidence e

theorem PlaneIncidence.before_transport {P Q : PhysicalNormalPlane} (e : P=Q)
    (X : PlaneIncidence P) : ((e ▸ X : PlaneIncidence Q)).before=X.before := by
  cases e
  rfl

theorem PhysicalDevelopedRegistry.indexedIncidence_before (R : PhysicalDevelopedRegistry T H) (h : H)
    (i : Fin (R.walk h).length) :
    (R.indexedIncidence h i).before=(R.incidence (R.walk h)[i.val]).before :=
  PlaneIncidence.before_transport _ _

theorem PlaneIncidence.after_transport {P Q : PhysicalNormalPlane} (e : P=Q)
    (X : PlaneIncidence P) : ((e ▸ X : PlaneIncidence Q)).after=X.after := by
  cases e
  rfl

theorem PhysicalDevelopedRegistry.indexedIncidence_after (R : PhysicalDevelopedRegistry T H) (h : H)
    (i : Fin (R.walk h).length) :
    (R.indexedIncidence h i).after=(R.incidence (R.walk h)[i.val]).after :=
  PlaneIncidence.after_transport _ _

theorem PlaneIncidence.transition_transport {P Q : PhysicalNormalPlane} (e : P=Q)
    (X : PlaneIncidence P) (p : Coord→EdgeMetric Coord) : ((e ▸ X : PlaneIncidence Q)).transition p=X.transition p := by
  cases e
  rfl

theorem PhysicalDevelopedRegistry.indexedIncidence_transition (R : PhysicalDevelopedRegistry T H) (h : H)
    (i : Fin (R.walk h).length) (p : Coord→EdgeMetric Coord) :
    (R.indexedIncidence h i).transition p=(R.incidence (R.walk h)[i.val]).transition p :=
  PlaneIncidence.transition_transport _ _ p

theorem PhysicalDevelopedRegistry.indexedIncidence_matches (R : PhysicalDevelopedRegistry T H)
    (h : H) (i : Fin (R.walk h).length) :
    (R.indexedIncidence h i).after=(R.indexedIncidence h (finRotate _ i)).before := by
  rw [R.indexedIncidence_after,R.indexedIncidence_before]
  exact (R.cells_close h).after_rotate i

theorem PhysicalDevelopedRegistry.defect_indexed (R : PhysicalDevelopedRegistry T H)
    (h : H) (p : Coord→EdgeMetric Coord) :
    R.defect p h=-(∑ i : Fin (R.walk h).length,(R.indexedIncidence h i).transition p) := by
  unfold PhysicalDevelopedRegistry.defect PhysicalDevelopedRegistry.holonomy
  rw [developedAlong_is_boost]
  change -(0+(((R.walk h).map (fun e => (R.incidence e).transition p)).sum)*1)=_
  rw [zero_add,mul_one]
  congr 1
  simp only [R.indexedIncidence_transition]
  have he : (R.walk h).map (fun e => (R.incidence e).transition p)=
      List.ofFn (fun i : Fin (R.walk h).length => (R.incidence (R.walk h)[i.val]).transition p) := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp
  rw [he,List.sum_ofFn]

/-- This derivative is the exact defect of the same stored registered
physical walk consumed by the varying-mesh weak-limit proof. -/
theorem PhysicalDevelopedRegistry.actual_geodesic_length_defect_first_deriv
    (R : PhysicalDevelopedRegistry T H) (h : H) (p : Coord→EdgeMetric Coord)
    (E : AffineCell→Vtx→Vtx→FlatEdgeFamily Coord)
    (base : ∀ i j k u v,(E (R.indexedIncidence h i).after j k).G u v=flatPair u v)
    (pert : ∀ i j k,(E (R.indexedIncidence h i).after j k).k=p)
    (start : ∀ i j k,(E (R.indexedIncidence h i).after j k).s=(R.indexedIncidence h i).after.vertex j)
    (dir : ∀ i j k,(E (R.indexedIncidence h i).after j k).e=
      (R.indexedIncidence h i).after.vertex k-(R.indexedIncidence h i).after.vertex j)
    (pos : Fin (R.walk h).length→Bool)
    (strict : ∀ i, let X := R.indexedIncidence h; let j := finRotate _ i
      if pos i then 0<SignedGramAngle.orientedArea (X i).ray (X j).ray
      else SignedGramAngle.orientedArea (X i).ray (X j).ray<0)
    (hn : let P := physicalAnchor R.A (R.ref h); let x := P.triangle.tangent (refAxis 0)
      let y := P.triangle.tangent (refAxis 1)
      flatPair x x*flatPair y y-(flatPair x y)^2≠0) :
    HasDerivAt (fun a =>
      let P := physicalAnchor R.A (R.ref h)
      let X := R.indexedIncidence h
      ∑ i : Fin (R.walk h).length,P.actualEdgeWedge (X i).after
        (fun j k => (E (X i).after j k).energy a) (pos i) (X i).ray (X (finRotate _ i)).ray)
      (R.defect p h) 0 := by
  rw [R.defect_indexed]
  exact indexed_actual_geodesic_wedges_first_deriv (R.indexedIncidence h) (finRotate _) p E
    (R.indexedIncidence_matches h) base pert start dir pos strict hn

end
end SAQG.Sections.Gravity.ReggeInterpolation
