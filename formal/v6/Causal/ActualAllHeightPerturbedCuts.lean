import Causal.ActualAllHeightInterior
import Causal.ActualSubdivisionDefect

/-! Any two actual adjacent strict real-height source moves can use
the same *perturbed* boundary table by alternating the registered
opposite-pole section. No matching of independent pole solutions or
quadratic self-phases is included in the statement. -/
namespace SAQG.Causal.FacetTransport
noncomputable section
set_option maxHeartbeats 750000

def actualRealHeightSlice (b : Bool) (x y : ℝ) (q : UVEndpoint) (u : ℝ) : NorthLengthVariation :=
  if b then secondChronologicalLinearSlice ((x*q.1,y*q.2),u)
  else directChronologicalLinearSlice ((x*q.1,y*q.2),u)

theorem actual_real_height_perturbations_read_physical_q (b : Bool) {x y : ℝ} (hx : x≠0) (hy : y≠0)
    (q : UVEndpoint) (u : ℝ) :
    physicalQ x (actualOldControlRead (actualRealHeightSlice b x y q u))=q.1 ∧
      physicalQ y (actualNewControlRead (actualRealHeightSlice b x y q u))=q.2 := by
  cases b <;>
    norm_num [actualRealHeightSlice,direct_chronological_linear_slice_value,second_chronological_linear_slice_value,
      physicalQ,gaugeInvariant,poleSum,equatorSum,actualOldControlRead,actualNewControlRead,
      directOldControl,directNewControl,secondOldControl,secondNewControl,chronControl,chronControlSlot,
      chronologicalOldPole,chronologicalNewPole,oldLengthSlot,newLengthSlot,northPoleImpulse,
      Pi.single_apply,Pi.add_apply,Pi.smul_apply,Fin.ext_iff] <;>
    field_simp [hx,hy]
  all_goals trivial

theorem actual_real_height_alternating_same_perturbed_cut (b : Bool) (x y z p q r u v : ℝ) :
    actualNewControlRead (actualRealHeightSlice b x y (p,q) u)=
      actualOldControlRead (actualRealHeightSlice (!b) y z (q,r) v) := by
  funext i
  cases b <;> cases i <;>
    norm_num [actualRealHeightSlice,direct_chronological_linear_slice_value,second_chronological_linear_slice_value,
      actualOldControlRead,actualNewControlRead,directOldControl,directNewControl,secondOldControl,secondNewControl,
      chronControl,chronControlSlot,chronologicalOldPole,chronologicalNewPole,oldLengthSlot,newLengthSlot,northPoleImpulse,
      Pi.single_apply,Pi.add_apply,Pi.smul_apply,Fin.ext_iff]

theorem actual_real_height_alternating_same_full_legs (b : Bool) (x y z p q r u v : ℝ) (i : Link) :
    referenceVaried (heightRegistration x y+actualRealHeightSlice b x y (p,q) u) .new (.shell i) =
      referenceVaried (heightRegistration y z+actualRealHeightSlice (!b) y z (q,r) v) .old (.shell i) := by
  have P := congrFun (actual_real_height_alternating_same_perturbed_cut b x y z p q r u v) i
  change actualRealHeightSlice b x y (p,q) u (newLengthSlot i)=
    actualRealHeightSlice (!b) y z (q,r) v (oldLengthSlot i) at P
  have E : referenceVaried (heightRegistration x y) .new (.shell i)=
      referenceVaried (heightRegistration y z) .old (.shell i) := by
    rw [actual_all_height_length_read,actual_all_height_length_read]
    exact actual_inserted_height_leg_table x y z i
  simp only [referenceVaried,northLengthChange,Pi.add_apply] at E ⊢
  linarith

#print axioms actual_real_height_perturbations_read_physical_q
#print axioms actual_real_height_alternating_same_perturbed_cut
#print axioms actual_real_height_alternating_same_full_legs
end
end SAQG.Causal.FacetTransport
