import Gravity.ReggeRegistryLengthJet
import Gravity.ReggePhysicalMeshClosure

/-! Each registered physical hinge chooses one maximal incident 4-cell
from its actual nonempty cyclic walk. The same cell is identified in the
global mesh registry via the actual incident facet, never supplied as
a separate abstract ownership map. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 850000

variable {Q T E H : Type} {cell : Q→SpacelikeCell4}

def MeshFaceIncidences.actualAfterCell (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A) (e : T×TriangleLabel) : Q :=
  match (D.incidence e).side with
  | .left => (M.occurrence (.inl (e.1,true))).1
  | .right => (M.occurrence (.inl (e.1,false))).1

theorem MeshFaceIncidences.actualAfterCell_matches (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A) (e : T×TriangleLabel) :
    (cell (M.actualAfterCell D e)).S=(D.incidence e).after := by
  unfold MeshFaceIncidences.actualAfterCell PlaneIncidence.after
  cases he : (D.incidence e).side with
  | left => exact (M.interior e.1).future_cell
  | right => exact (M.interior e.1).past_cell

def MeshFaceIncidences.indexedActualAfterCell (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A) (h : H) (i : Fin (D.walk h).length) : Q :=
  M.actualAfterCell D (D.walk h)[i.val]

theorem MeshFaceIncidences.indexedActualAfterCell_matches (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A) (h : H) (i : Fin (D.walk h).length) :
    (cell (M.indexedActualAfterCell D h i)).S=(D.indexedIncidence h i).after := by
  rw [D.indexedIncidence_after]
  exact M.actualAfterCell_matches D _

theorem PhysicalDevelopedRegistry.hingeWalkLength_pos (D : PhysicalDevelopedRegistry T H)
    (h : H) : 0<(D.walk h).length :=
  List.length_pos_of_mem ((D.covers h (D.ref h)).mpr (D.ref_on_hinge h))

theorem PhysicalDevelopedRegistry.exists_max_incident (D : PhysicalDevelopedRegistry T H) (h : H) :
    ∃ i : Fin (D.walk h).length,∀ j : Fin (D.walk h).length,
      (D.indexedIncidence h j).after.h≤(D.indexedIncidence h i).after.h := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (D.walk h).length))
    (fun i => (D.indexedIncidence h i).after.h)
    ⟨⟨0,D.hingeWalkLength_pos h⟩,Finset.mem_univ _⟩
  exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩

def PhysicalDevelopedRegistry.maxIncidentIndex (D : PhysicalDevelopedRegistry T H) (h : H) :
    Fin (D.walk h).length := Classical.choose (D.exists_max_incident h)

def PhysicalDevelopedRegistry.localHingeScale (D : PhysicalDevelopedRegistry T H) (h : H) : ℝ :=
  (D.indexedIncidence h (D.maxIncidentIndex h)).after.h

theorem PhysicalDevelopedRegistry.localHingeScale_pos (D : PhysicalDevelopedRegistry T H) (h : H) :
    0<D.localHingeScale h :=
  (D.indexedIncidence h (D.maxIncidentIndex h)).after_size

theorem PhysicalDevelopedRegistry.indexedAfter_size_le_hingeScale
    (D : PhysicalDevelopedRegistry T H) (h : H) (i : Fin (D.walk h).length) :
    (D.indexedIncidence h i).after.h≤D.localHingeScale h :=
  Classical.choose_spec (D.exists_max_incident h) i

theorem PhysicalDevelopedRegistry.indexedBefore_size_le_hingeScale
    (D : PhysicalDevelopedRegistry T H) (h : H) (i : Fin (D.walk h).length) :
    (D.indexedIncidence h i).before.h≤D.localHingeScale h := by
  let j := (finRotate (D.walk h).length).symm i
  have he : (D.indexedIncidence h j).after=(D.indexedIncidence h i).before := by
    have hr := D.indexedIncidence_matches h j
    simpa only [j,Equiv.apply_symm_apply] using hr
  rw [←he]
  exact D.indexedAfter_size_le_hingeScale h j

def MeshFaceIncidences.maxHingeOwner (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A) (h : H) : Q :=
  M.indexedActualAfterCell D h (D.maxIncidentIndex h)

theorem MeshFaceIncidences.maxHingeOwner_matches (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A) (h : H) :
    (cell (M.maxHingeOwner D h)).S=(D.indexedIncidence h (D.maxIncidentIndex h)).after :=
  M.indexedActualAfterCell_matches D h (D.maxIncidentIndex h)

theorem MeshFaceIncidences.maxHingeOwner_scale (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A) (h : H) :
    (cell (M.maxHingeOwner D h)).S.h=D.localHingeScale h := by
  simpa only [PhysicalDevelopedRegistry.localHingeScale] using
    congrArg AffineCell.h (M.maxHingeOwner_matches D h)

theorem MeshFaceIncidences.localHingeScale_le_global_max
    (D : PhysicalDevelopedRegistry T H) (M : MeshFaceIncidences Q T E cell D.A) (a : ℝ)
    (hs : ∀ q,(cell q).S.h≤a) (h : H) : D.localHingeScale h≤a := by
  rw [←M.maxHingeOwner_scale D]
  exact hs _


def PhysicalDevelopedRegistry.maxOwnerIncidence (D : PhysicalDevelopedRegistry T H)
    (h : H) : T×TriangleLabel := (D.walk h)[(D.maxIncidentIndex h).val]

theorem PhysicalDevelopedRegistry.maxOwnerIncidence_registered (D : PhysicalDevelopedRegistry T H)
    (h : H) : D.hinge (D.maxOwnerIncidence h)=h :=
  (D.covers h _).mp (List.getElem_mem (D.maxIncidentIndex h).isLt)

def PhysicalDevelopedRegistry.afterOccurrenceTag (D : PhysicalDevelopedRegistry T H)
    (e : T×TriangleLabel) : (T×Bool)⊕E :=
  .inl (e.1,match (D.incidence e).side with | .left => true | .right => false)

theorem MeshFaceIncidences.afterOccurrenceTag_cell (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A) (e : T×TriangleLabel) :
    (M.occurrence (D.afterOccurrenceTag (E:=E) e)).1=M.actualAfterCell D e := by
  unfold PhysicalDevelopedRegistry.afterOccurrenceTag MeshFaceIncidences.actualAfterCell
  cases (D.incidence e).side <;> rfl

def MeshFaceIncidences.ownerLocalLabel (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A) (h : H) : Vtx×TriangleLabel :=
  ((M.occurrence (D.afterOccurrenceTag (E:=E) (D.maxOwnerIncidence h))).2,
    (D.maxOwnerIncidence h).2)

theorem MeshFaceIncidences.ownerOccurrence_cell (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A) (h : H) :
    (M.occurrence (D.afterOccurrenceTag (E:=E) (D.maxOwnerIncidence h))).1=M.maxHingeOwner D h := by
  exact M.afterOccurrenceTag_cell D (D.maxOwnerIncidence h)

theorem MeshFaceIncidences.ownerLocalLabel_injOn (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A) (q : Q) :
    Set.InjOn (M.ownerLocalLabel D) {h | M.maxHingeOwner D h=q} := by
  intro h hh j hj he
  have hOwner : M.maxHingeOwner D h=M.maxHingeOwner D j :=
    (show M.maxHingeOwner D h=q from hh).trans (show M.maxHingeOwner D j=q from hj).symm
  have hSlot := congrArg Prod.fst he
  have hTri := congrArg Prod.snd he
  have hp : M.occurrence (D.afterOccurrenceTag (E:=E) (D.maxOwnerIncidence h))=
      M.occurrence (D.afterOccurrenceTag (E:=E) (D.maxOwnerIncidence j)) :=
    Prod.ext ((M.ownerOccurrence_cell D h).trans (hOwner.trans (M.ownerOccurrence_cell D j).symm)) hSlot
  have hTag := M.occurrence.injective hp
  have hFacet' := congrArg (Sum.elim (fun f : T×Bool => some f.1)
    (fun _ : E => (none : Option T))) hTag
  change some (D.maxOwnerIncidence h).1=some (D.maxOwnerIncidence j).1 at hFacet'
  have hFacet : (D.maxOwnerIncidence h).1=(D.maxOwnerIncidence j).1 := Option.some.inj hFacet' 
  have hReg := congrArg D.hinge (Prod.ext hFacet hTri)
  simpa only [D.maxOwnerIncidence_registered] using hReg

theorem MeshFaceIncidences.owner_fiber_card_le_twenty [Fintype H] [DecidableEq Q]
    (D : PhysicalDevelopedRegistry T H) (M : MeshFaceIncidences Q T E cell D.A) (q : Q) :
    (Finset.univ.filter (fun h => M.maxHingeOwner D h=q)).card≤20 := by
  classical
  let S := Finset.univ.filter (fun h => M.maxHingeOwner D h=q)
  have hS : (S : Set H)={h | M.maxHingeOwner D h=q} := by ext h; simp [S]
  have hInj : (S : Set H).InjOn (M.ownerLocalLabel D) := by
    rw [hS]
    exact M.ownerLocalLabel_injOn D q
  have hc := Finset.card_le_card_of_injOn (s:=S)
    (t:=(Finset.univ : Finset (Vtx×TriangleLabel))) (M.ownerLocalLabel D)
    (fun _ _ => Finset.mem_univ _) hInj
  change S.card≤20
  simpa [Vtx,TriangleLabel] using hc

end
end SAQG.Sections.Gravity.ReggeInterpolation
