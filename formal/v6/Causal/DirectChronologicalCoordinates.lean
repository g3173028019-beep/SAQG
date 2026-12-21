import Causal.DirectChronologicalRaw

/-! The independently registered direct 1→3 scalar pole problem, translated
to its own true nonsymmetric flat basepoint. The opposite-pole section
at its endpoints is a genuine section of the same source Q coordinate. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

abbrev directChronologicalBase : NorthLengthVariation := chronReference .direct

def directChronologicalTotal (c : ℝ) (a : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation) : ℝ :=
  actualRegisteredTotal c a (directChronologicalBase+d)

def directChronologicalPole (c : ℝ) (a : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation) : ℝ :=
  lengthDirectional (directChronologicalTotal c a) d northPoleImpulse

theorem direct_chronological_neighborhood :
    ∃ S : Set NorthLengthVariation, IsOpen S ∧ (0:NorthLengthVariation)∈S ∧
      ∀ d∈S, ClosedBranchAt (directChronologicalBase+d) ∧ ExteriorBranchAt (directChronologicalBase+d) := by
  obtain ⟨S,ho,hd,H⟩ := actual_branches_common_open_at directChronologicalBase
    (actual_chronological_closed_branch .direct) (actual_chronological_exterior_branch .direct)
  refine ⟨(fun d : NorthLengthVariation => directChronologicalBase+d)⁻¹' S,
    ho.preimage (continuous_const.add continuous_id),?_,fun _ h => H _ h⟩
  simpa only [Set.mem_preimage,add_zero] using hd

theorem direct_chronological_total_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (C : ClosedBranchAt (directChronologicalBase+d)) (B : ExteriorBranchAt (directChronologicalBase+d))
    (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    ContDiffAt ℝ n (directChronologicalTotal c a) d :=
  (actual_registered_total_smooth n _ C B c a).comp d (contDiffAt_const.add contDiffAt_id)

theorem direct_translation_derivative (c : ℝ) (a : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation)
    (H : DifferentiableAt ℝ (actualRegisteredTotal c a) (directChronologicalBase+d)) :
    fderiv ℝ (directChronologicalTotal c a) d =
      fderiv ℝ (actualRegisteredTotal c a) (directChronologicalBase+d) := by
  have A := (hasFDerivAt_id (𝕜:=ℝ) d).const_add directChronologicalBase
  have J := H.hasFDerivAt.comp d A
  change fderiv ℝ (actualRegisteredTotal c a ∘ fun e => directChronologicalBase+e) d=_
  simpa only [ContinuousLinearMap.comp_id] using J.fderiv

theorem direct_translated_control_gradient (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (u : NorthLengthVariation) :
    (fun d => lengthDirectional (directChronologicalTotal c a) d u) =ᶠ[𝓝 (0:NorthLengthVariation)]
      (fun d => lengthDirectional (actualRegisteredTotal c a) (directChronologicalBase+d) u) := by
  obtain ⟨S,ho,h0,H⟩ := direct_chronological_neighborhood
  have N : ∀ᶠ d in 𝓝 (0:NorthLengthVariation), d∈S := ho.mem_nhds h0
  filter_upwards [N] with d hd
  unfold lengthDirectional
  rw [direct_translation_derivative c a d ((actual_registered_total_smooth 1 _
    (H d hd).1 (H d hd).2 c a).differentiableAt (by norm_num))]

theorem direct_control_direct_derivative (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (u : NorthLengthVariation) :
    fderiv ℝ (fun d => lengthDirectional (directChronologicalTotal c a) d u) 0 =
      fderiv ℝ (fun d => lengthDirectional (actualRegisteredTotal c a) d u) directChronologicalBase := by
  rw [(direct_translated_control_gradient c a u).fderiv_eq]
  have W : ContDiffAt ℝ 1 (fun d => lengthDirectional (actualRegisteredTotal c a) d u) directChronologicalBase :=
    ((actual_registered_total_smooth 2 _ (actual_chronological_closed_branch .direct)
      (actual_chronological_exterior_branch .direct) c a).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have F : DifferentiableAt ℝ (fun d => lengthDirectional (actualRegisteredTotal c a) d u)
      (directChronologicalBase+(0:NorthLengthVariation)) := by
    rw [add_zero]
    exact W.differentiableAt (by norm_num)
  have J := F.hasFDerivAt.comp (0:NorthLengthVariation)
    ((hasFDerivAt_id (0:NorthLengthVariation)).const_add directChronologicalBase)
  change fderiv ℝ ((fun d => lengthDirectional (actualRegisteredTotal c a) d u) ∘
      (fun e => directChronologicalBase+e)) 0=_
  simpa only [ContinuousLinearMap.comp_id,add_zero] using J.fderiv

theorem direct_chronological_pole_stationary (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    directChronologicalPole c a 0=0 := by
  unfold directChronologicalPole
  have J := (direct_translated_control_gradient c a northPoleImpulse).self_of_nhds
  change lengthDirectional (directChronologicalTotal c a) 0 northPoleImpulse =
    lengthDirectional (actualRegisteredTotal c a) (directChronologicalBase+0) northPoleImpulse at J
  rw [J,add_zero]
  exact actual_chronological_pole_stationary .direct c a

theorem direct_chronological_pole_derivatives (c : ℝ) (a : RegisteredOpenHinge→ℝ) (k : Fin 3) :
    fderiv ℝ (directChronologicalPole c a) 0 (chronControl .direct k)=actualChronologicalPoleRow .direct c k := by
  unfold directChronologicalPole
  rw [direct_control_direct_derivative]
  exact exact_actual_chronological_pole_rows .direct c a k

theorem direct_chronological_raw_mixed_zero (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    lengthDirectional (fun d => lengthDirectional (directChronologicalTotal c a) d directOldControl) 0 directNewControl=0 := by
  unfold lengthDirectional
  change fderiv ℝ (fun d => lengthDirectional (directChronologicalTotal c a) d directOldControl) 0 directNewControl=0
  rw [direct_control_direct_derivative]
  exact exact_actual_direct_raw_mixed_zero directChronologicalBase (actual_chronological_closed_branch .direct)
    (actual_chronological_exterior_branch .direct) c a

def directChronologicalLinearSlice : (UVEndpoint×ℝ)→L[ℝ]NorthLengthVariation :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ UVEndpoint ℝ)).smulRight directOldControl) +
  (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ UVEndpoint ℝ)).smulRight directNewControl) +
  (ContinuousLinearMap.snd ℝ UVEndpoint ℝ).smulRight northPoleImpulse

@[simp] theorem direct_chronological_linear_slice_value (z : UVEndpoint×ℝ) :
    directChronologicalLinearSlice z=z.1.1•directOldControl+z.1.2•directNewControl+z.2•northPoleImpulse := by
  simp [directChronologicalLinearSlice]

def directPhysicalUV (q : UVEndpoint) : UVEndpoint := (q.1,3*q.2)

theorem direct_actual_uses_source_Q_coordinates (q : UVEndpoint) (u : ℝ) :
    physicalQ 1 (actualOldControlRead (directChronologicalLinearSlice (directPhysicalUV q,u)))=q.1 ∧
    physicalQ 3 (actualNewControlRead (directChronologicalLinearSlice (directPhysicalUV q,u)))=q.2 := by
  simp only [direct_chronological_linear_slice_value,directPhysicalUV]
  norm_num [physicalQ,gaugeInvariant,poleSum,equatorSum,actualOldControlRead,actualNewControlRead,
    directOldControl,directNewControl,chronControl,chronControlSlot,chronologicalOldPole,chronologicalNewPole,
    oldLengthSlot,newLengthSlot,northPoleImpulse,Pi.single_apply,Pi.add_apply,Pi.smul_apply,Fin.ext_iff]

#print axioms direct_chronological_pole_derivatives
#print axioms direct_chronological_raw_mixed_zero
#print axioms direct_actual_uses_source_Q_coordinates
end
end SAQG.Causal.FacetTransport
