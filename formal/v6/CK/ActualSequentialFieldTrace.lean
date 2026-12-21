import CK.ActualMarkRowReadback
/-! The splice preserves the actual angular first jet of the previous
native history. The new normal jet is exactly the selected Cauchy velocity
and the mixed derivative is its literal tangential derivative. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

theorem actual_prior_angular_jet_is_true_next_Cauchy_trace
    (previous next : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput)
    (X : TX JointTransverse→MovingInput) (x y : JointTransverse)
    (HA : AnalyticAt ℝ X (0,x))
    (HP : AnalyticAt ℝ prior (incomingParameterSlice next x))
    (Trace : (fun z=>X (0,z))=ᶠ[𝓝 x]actualIncomingPosition next prior) :
    X (0,x)=priorNativeOnStage previous prior (nativeStageHandoff previous next x) ∧
    readPartial X (stageSpatialDir y) (0,x)=
      readPartial (priorNativeOnStage previous prior) (nativeStageHandoff previous next y)
        (nativeStageHandoff previous next x) := by
  let P:=priorNativeOnStage previous prior
  let L:=nativeStageHandoff previous next
  let K : JointTransverse→L[ℝ]TX JointTransverse:=ContinuousLinearMap.inr ℝ ℝ JointTransverse
  have EP : (nativeParameterChart previous).symm (L x)=incomingParameterSlice next x :=
    (nativeParameterChart previous).symm_apply_apply _
  have PA : AnalyticAt ℝ P (L x) :=
    AnalyticAt.comp (f:=⇑(nativeParameterChart previous).symm) (g:=prior) (EP.symm ▸ HP)
      ((nativeParameterChart previous).symm.analyticAt _)
  have E : X ∘ K=ᶠ[𝓝 x]P ∘ L :=
    (actual_sequential_position_is_native_prior_pullback previous next prior) ▸ Trace
  refine ⟨E.eq_of_nhds,?_⟩
  have FX := (HA.differentiableAt.hasFDerivAt.comp x K.hasFDerivAt).fderiv
  have FP := (PA.differentiableAt.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  have Both := FX.symm.trans ((E.fderiv_eq (𝕜:=ℝ)).trans FP)
  exact congrArg (fun h : JointTransverse→L[ℝ]MovingInput=>h y) Both

theorem actual_prior_angular_second_is_true_next_Cauchy_trace
    (previous next : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput)
    (X : TX JointTransverse→MovingInput) (x y : JointTransverse)
    (HA : AnalyticAt ℝ X (0,x))
    (HP : AnalyticAt ℝ prior (incomingParameterSlice next x))
    (Trace : (fun z=>X (0,z))=ᶠ[𝓝 x]actualIncomingPosition next prior) :
    readPartial (readPartial X (stageSpatialDir y)) (stageSpatialDir y) (0,x)=
      readPartial (readPartial (priorNativeOnStage previous prior) (nativeStageHandoff previous next y))
        (nativeStageHandoff previous next y) (nativeStageHandoff previous next x) := by
  let P:=priorNativeOnStage previous prior
  let L:=nativeStageHandoff previous next
  let K : JointTransverse→L[ℝ]TX JointTransverse:=ContinuousLinearMap.inr ℝ ℝ JointTransverse
  have EP : (nativeParameterChart previous).symm (L x)=incomingParameterSlice next x :=
    (nativeParameterChart previous).symm_apply_apply _
  have PA : AnalyticAt ℝ P (L x) :=
    AnalyticAt.comp (f:=⇑(nativeParameterChart previous).symm) (g:=prior) (EP.symm ▸ HP)
      ((nativeParameterChart previous).symm.analyticAt _)
  have Xs : ∀ᶠ z in 𝓝 x,AnalyticAt ℝ X (0,z) :=
    K.continuous.continuousAt.tendsto.eventually HA.eventually_analyticAt
  have Ps : ∀ᶠ z in 𝓝 x,AnalyticAt ℝ prior (incomingParameterSlice next z) :=
    (incomingParameterSlice next).continuous.continuousAt.tendsto.eventually HP.eventually_analyticAt
  have Twice := eventually_eventually_nhds.mpr Trace
  have G : (readPartial X (stageSpatialDir y)) ∘ K=ᶠ[𝓝 x](readPartial P (L y)) ∘ L := by
    filter_upwards [Xs,Ps,Twice] with z Xz Pz Ez
    exact (actual_prior_angular_jet_is_true_next_Cauchy_trace previous next prior X z y Xz Pz Ez).2
  have FX := ((original_ck_partial_analytic HA (stageSpatialDir y)).differentiableAt.hasFDerivAt.comp x K.hasFDerivAt).fderiv
  have FP := ((original_ck_partial_analytic PA (L y)).differentiableAt.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  exact congrArg (fun h : JointTransverse→L[ℝ]MovingInput=>h y)
    (FX.symm.trans ((G.fderiv_eq (𝕜:=ℝ)).trans FP))

theorem actual_prior_mark_is_true_next_Cauchy_trace
    (p : ChartParameters) (previous next : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput)
    (X : TX JointTransverse→MovingInput) (x y : JointTransverse)
    (HA : AnalyticAt ℝ X (0,x))
    (HP : AnalyticAt ℝ prior (incomingParameterSlice next x))
    (Trace : (fun z=>X (0,z))=ᶠ[𝓝 x]actualIncomingPosition next prior) :
    actualHistoryMark p X (stageSpatialDir y) (0,x)=
      actualHistoryMark p (priorNativeOnStage previous prior) (nativeStageHandoff previous next y)
        (nativeStageHandoff previous next x) := by
  obtain ⟨E,F⟩:=actual_prior_angular_jet_is_true_next_Cauchy_trace previous next prior X x y HA HP Trace
  unfold actualHistoryMark
  rw [E,F]

theorem actual_selected_normal_velocity_and_mixed_jet_on_next_Cauchy_slice
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (X : TX P→MovingInput) (V : P→MovingInput) (x y : P)
    (H : AnalyticAt ℝ X (0,x))
    (E : (fun z=>readPartial X eₜ (0,z))=ᶠ[𝓝 x]V) :
    readPartial X eₜ (0,x)=V x ∧
      readPartial (readPartial X eₜ) (stageSpatialDir y) (0,x)=fderiv ℝ V x y := by
  let K : P→L[ℝ]TX P:=ContinuousLinearMap.inr ℝ ℝ P
  let U:=readPartial X eₜ
  have G : U ∘ K=ᶠ[𝓝 x]V := E
  have T := ((original_ck_partial_analytic H eₜ).differentiableAt.hasFDerivAt.comp x K.hasFDerivAt).fderiv
  exact ⟨G.eq_of_nhds,congrArg (fun M : P→L[ℝ]MovingInput=>M y) (T.symm.trans (G.fderiv_eq (𝕜:=ℝ)))⟩

/-- The actual P and Q readings at the next Cauchy launch are determined
by the past angular position germ and the selected native velocity; in
particular no mixed derivative of the future solution is an extra datum. -/
theorem actual_chosen_next_launch_mark_rows
    (p : ChartParameters) (previous next : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput)
    (X : TX JointTransverse→MovingInput) (V : JointTransverse→MovingInput) (x y : JointTransverse)
    (HA : AnalyticAt ℝ X (0,x))
    (HP : AnalyticAt ℝ prior (incomingParameterSlice next x))
    (Pos : (fun z=>X (0,z))=ᶠ[𝓝 x]actualIncomingPosition next prior)
    (Vel : (fun z=>readPartial X eₜ (0,z))=ᶠ[𝓝 x]V) :
    let Y:=priorNativeOnStage previous prior
    let F:=nativeStageHandoff previous next
    let k:=F x
    let u:=F y
    actualHistoryMarkP p X eₜ (stageSpatialDir y) (0,x) (readPartial X eₜ (0,x))=
      covectorP (movingActualMark p) (Y k,readPartial Y u k) (V x) ∧
    (actualHistoryAngularLower X (stageSpatialDir y) eₜ (0,x)).qsy=fderiv ℝ V x y := by
  intro Y F k u
  obtain ⟨E,J⟩:=actual_prior_angular_jet_is_true_next_Cauchy_trace previous next prior X x y HA HP Pos
  obtain ⟨W,M⟩:=actual_selected_normal_velocity_and_mixed_jet_on_next_Cauchy_slice X V x y HA Vel
  refine ⟨?_,M⟩
  unfold actualHistoryMarkP
  rw [E,J,W]

/-- Both source launch rows are exactly the prior chart angular jet
and selected velocity. All future mixed/spatial jets are eliminated. -/
theorem actual_chosen_next_launch_Q_is_prior_angular_jet
    (p : ChartParameters) (previous next : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput)
    (X : TX JointTransverse→MovingInput) (V : JointTransverse→MovingInput) (x y : JointTransverse)
    (HA : AnalyticAt ℝ X (0,x))
    (HP : AnalyticAt ℝ prior (incomingParameterSlice next x))
    (Pos : (fun z=>X (0,z))=ᶠ[𝓝 x]actualIncomingPosition next prior)
    (Vel : (fun z=>readPartial X eₜ (0,z))=ᶠ[𝓝 x]V) :
    let Y:=priorNativeOnStage previous prior
    let F:=nativeStageHandoff previous next
    let k:=F x
    let u:=F y
    let j : LowerAngularJet MovingInput:=
      ⟨Y k,readPartial Y u k,readPartial (readPartial Y u) u k,V x,fderiv ℝ V x y⟩
    actualHistoryMarkQ p X eₜ (stageSpatialDir y) (0,x) (readPartial X eₜ (0,x))=
      localJetQ (movingActualMark p) j (V x) := by
  intro Y F k u j
  obtain ⟨E,J⟩:=actual_prior_angular_jet_is_true_next_Cauchy_trace previous next prior X x y HA HP Pos
  obtain ⟨W,M⟩:=actual_selected_normal_velocity_and_mixed_jet_on_next_Cauchy_slice X V x y HA Vel
  have H:=actual_prior_angular_second_is_true_next_Cauchy_trace previous next prior X x y HA HP Pos
  unfold actualHistoryMarkQ actualHistoryAngularLower
  rw [E,J,H,W,M]

#print axioms actual_prior_angular_jet_is_true_next_Cauchy_trace
#print axioms actual_prior_angular_second_is_true_next_Cauchy_trace
#print axioms actual_prior_mark_is_true_next_Cauchy_trace
#print axioms actual_selected_normal_velocity_and_mixed_jet_on_next_Cauchy_slice
#print axioms actual_chosen_next_launch_mark_rows
#print axioms actual_chosen_next_launch_Q_is_prior_angular_jet
end
end SAQG.Sections.Gravity.MaterialExterior
