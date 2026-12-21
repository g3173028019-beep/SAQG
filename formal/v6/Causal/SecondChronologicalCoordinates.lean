import Causal.ActualSwappedRawMixed

/-! The second actual registered scalar pole problem, translated to its
true flat basepoint. Its physical entrance uses the preceding step's
same V section of the literal shared p=2 cut. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

abbrev secondChronologicalBase : NorthLengthVariation := chronReference .second

def secondChronologicalTotal (c : ℝ) (a : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation) : ℝ :=
  actualRegisteredTotal c a (secondChronologicalBase+d)

def secondChronologicalPole (c : ℝ) (a : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation) : ℝ :=
  lengthDirectional (secondChronologicalTotal c a) d northPoleImpulse

theorem second_chronological_neighborhood :
    ∃ S : Set NorthLengthVariation, IsOpen S ∧ (0:NorthLengthVariation)∈S ∧
      ∀ d∈S, ClosedBranchAt (secondChronologicalBase+d) ∧ ExteriorBranchAt (secondChronologicalBase+d) := by
  obtain ⟨S,ho,hd,H⟩ := actual_branches_common_open_at secondChronologicalBase
    (actual_chronological_closed_branch .second) (actual_chronological_exterior_branch .second)
  refine ⟨(fun d : NorthLengthVariation => secondChronologicalBase+d)⁻¹' S,
    ho.preimage (continuous_const.add continuous_id),?_,fun _ h => H _ h⟩
  simpa only [Set.mem_preimage,add_zero] using hd

theorem second_chronological_total_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (C : ClosedBranchAt (secondChronologicalBase+d)) (B : ExteriorBranchAt (secondChronologicalBase+d))
    (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    ContDiffAt ℝ n (secondChronologicalTotal c a) d :=
  (actual_registered_total_smooth n _ C B c a).comp d (contDiffAt_const.add contDiffAt_id)

theorem second_translation_derivative (c : ℝ) (a : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation)
    (H : DifferentiableAt ℝ (actualRegisteredTotal c a) (secondChronologicalBase+d)) :
    fderiv ℝ (secondChronologicalTotal c a) d =
      fderiv ℝ (actualRegisteredTotal c a) (secondChronologicalBase+d) := by
  have A := (hasFDerivAt_id (𝕜:=ℝ) d).const_add secondChronologicalBase
  have J := H.hasFDerivAt.comp d A
  change fderiv ℝ (actualRegisteredTotal c a ∘ fun e => secondChronologicalBase+e) d=_
  simpa only [ContinuousLinearMap.comp_id] using J.fderiv

theorem second_translated_control_gradient (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (u : NorthLengthVariation) :
    (fun d => lengthDirectional (secondChronologicalTotal c a) d u) =ᶠ[𝓝 (0:NorthLengthVariation)]
      (fun d => lengthDirectional (actualRegisteredTotal c a) (secondChronologicalBase+d) u) := by
  obtain ⟨S,ho,h0,H⟩ := second_chronological_neighborhood
  have N : ∀ᶠ d in 𝓝 (0:NorthLengthVariation), d∈S := ho.mem_nhds h0
  filter_upwards [N] with d hd
  unfold lengthDirectional
  rw [second_translation_derivative c a d ((actual_registered_total_smooth 1 _
    (H d hd).1 (H d hd).2 c a).differentiableAt (by norm_num))]

theorem second_control_second_derivative (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (u : NorthLengthVariation) :
    fderiv ℝ (fun d => lengthDirectional (secondChronologicalTotal c a) d u) 0 =
      fderiv ℝ (fun d => lengthDirectional (actualRegisteredTotal c a) d u) secondChronologicalBase := by
  rw [(second_translated_control_gradient c a u).fderiv_eq]
  have W : ContDiffAt ℝ 1 (fun d => lengthDirectional (actualRegisteredTotal c a) d u) secondChronologicalBase :=
    ((actual_registered_total_smooth 2 _ (actual_chronological_closed_branch .second)
      (actual_chronological_exterior_branch .second) c a).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have F : DifferentiableAt ℝ (fun d => lengthDirectional (actualRegisteredTotal c a) d u)
      (secondChronologicalBase+(0:NorthLengthVariation)) := by
    rw [add_zero]
    exact W.differentiableAt (by norm_num)
  have J := F.hasFDerivAt.comp (0:NorthLengthVariation)
    ((hasFDerivAt_id (0:NorthLengthVariation)).const_add secondChronologicalBase)
  change fderiv ℝ ((fun d => lengthDirectional (actualRegisteredTotal c a) d u) ∘
      (fun e => secondChronologicalBase+e)) 0=_
  simpa only [ContinuousLinearMap.comp_id,add_zero] using J.fderiv

theorem second_chronological_pole_stationary (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    secondChronologicalPole c a 0=0 := by
  unfold secondChronologicalPole
  have J := (second_translated_control_gradient c a northPoleImpulse).self_of_nhds
  change lengthDirectional (secondChronologicalTotal c a) 0 northPoleImpulse =
    lengthDirectional (actualRegisteredTotal c a) (secondChronologicalBase+0) northPoleImpulse at J
  rw [J,add_zero]
  exact actual_chronological_pole_stationary .second c a

theorem second_chronological_pole_derivatives (c : ℝ) (a : RegisteredOpenHinge→ℝ) (k : Fin 3) :
    fderiv ℝ (secondChronologicalPole c a) 0 (chronControl .second k)=actualChronologicalPoleRow .second c k := by
  unfold secondChronologicalPole
  rw [second_control_second_derivative]
  exact exact_actual_chronological_pole_rows .second c a k

theorem second_chronological_raw_mixed_zero (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    lengthDirectional (fun d => lengthDirectional (secondChronologicalTotal c a) d secondOldControl) 0 secondNewControl=0 := by
  unfold lengthDirectional
  change fderiv ℝ (fun d => lengthDirectional (secondChronologicalTotal c a) d secondOldControl) 0 secondNewControl=0
  rw [second_control_second_derivative]
  exact exact_actual_swapped_raw_mixed_zero secondChronologicalBase (actual_chronological_closed_branch .second)
    (actual_chronological_exterior_branch .second) c a

def secondChronologicalLinearSlice : (UVEndpoint×ℝ)→L[ℝ]NorthLengthVariation :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ UVEndpoint ℝ)).smulRight secondOldControl) +
  (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ UVEndpoint ℝ)).smulRight secondNewControl) +
  (ContinuousLinearMap.snd ℝ UVEndpoint ℝ).smulRight northPoleImpulse

@[simp] theorem second_chronological_linear_slice_value (z : UVEndpoint×ℝ) :
    secondChronologicalLinearSlice z=z.1.1•secondOldControl+z.1.2•secondNewControl+z.2•northPoleImpulse := by
  simp [secondChronologicalLinearSlice]

def secondPhysicalUV (q : UVEndpoint) : UVEndpoint := (2*q.1,3*q.2)

theorem second_actual_uses_source_Q_coordinates (q : UVEndpoint) (u : ℝ) :
    physicalQ 2 (actualOldControlRead (secondChronologicalLinearSlice (secondPhysicalUV q,u)))=q.1 ∧
    physicalQ 3 (actualNewControlRead (secondChronologicalLinearSlice (secondPhysicalUV q,u)))=q.2 := by
  simp only [second_chronological_linear_slice_value,secondPhysicalUV]
  norm_num [physicalQ,gaugeInvariant,poleSum,equatorSum,actualOldControlRead,actualNewControlRead,
    secondOldControl,secondNewControl,chronControl,chronControlSlot,chronologicalOldPole,chronologicalNewPole,
    oldLengthSlot,newLengthSlot,northPoleImpulse,Pi.single_apply,Pi.add_apply,Pi.smul_apply,Fin.ext_iff]

theorem actual_common_cut_has_same_length_perturbations (x m y u v : ℝ) :
    actualNewControlRead (actualLengthSlice (actualPhysicalUV (x,m),u))=
      actualOldControlRead (secondChronologicalLinearSlice (secondPhysicalUV (m,y),v)) := by
  funext i
  cases i <;>
    norm_num [actual_length_slice_value,actualPhysicalUV,second_chronological_linear_slice_value,secondPhysicalUV,
      actualOldControlRead,actualNewControlRead,oldUControl,newVControl,referenceControl,referenceControlSlot,
      secondOldControl,secondNewControl,chronControl,chronControlSlot,chronologicalOldPole,chronologicalNewPole,
      oldLengthSlot,newLengthSlot,northPoleImpulse,Pi.single_apply,Pi.add_apply,Pi.smul_apply,Fin.ext_iff]

theorem actual_common_cut_has_same_full_leg_lengths (x m y u v : ℝ) (i : Link) :
    referenceVaried (chronReference .first+actualLengthSlice (actualPhysicalUV (x,m),u)) .new (.shell i) =
      referenceVaried (secondChronologicalBase+secondChronologicalLinearSlice (secondPhysicalUV (m,y),v))
        .old (.shell i) := by
  have E := congrFun (actual_common_cut_has_same_length_perturbations x m y u v) i
  change actualLengthSlice (actualPhysicalUV (x,m),u) (newLengthSlot i)=
    secondChronologicalLinearSlice (secondPhysicalUV (m,y),v) (oldLengthSlot i) at E
  have F := exact_actual_inserted_cut_leg_lengths i
  simp only [referenceVaried,northLengthChange,Pi.add_apply] at F ⊢
  linarith

#print axioms second_chronological_pole_derivatives
#print axioms second_chronological_raw_mixed_zero
#print axioms actual_common_cut_has_same_full_leg_lengths
end
end SAQG.Causal.FacetTransport
