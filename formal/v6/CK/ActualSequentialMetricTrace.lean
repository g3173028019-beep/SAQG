import CK.HistoryTargetPullback
/-! The previous registered native stage supplies the next stage's
true induced spatial metric on the Cauchy slice. The coordinate map
is the literal native chart change, including its passive coordinates. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

def nativeStageHandoff (previous next : Equiv.Perm (Fin 3)) : JointTransverse→L[ℝ]TX JointTransverse :=
  (nativeParameterChart previous).toContinuousLinearMap.comp (incomingParameterSlice next)

def priorNativeOnStage (σ : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput) :
    TX JointTransverse→MovingInput := prior ∘ (nativeParameterChart σ).symm

theorem actual_sequential_position_is_native_prior_pullback
    (previous next : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput) :
    actualIncomingPosition next prior=priorNativeOnStage previous prior ∘ nativeStageHandoff previous next := by
  funext x
  change prior (incomingParameterSlice next x)=
    prior ((nativeParameterChart previous).symm ((nativeParameterChart previous) (incomingParameterSlice next x)))
  rw [ContinuousLinearEquiv.symm_apply_apply]

private theorem actual_target_velocity_respects_position_germ
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (p : ChartParameters) {x : P} {A B : P→MovingInput} (E : A=ᶠ[𝓝 x]B) (v : P) :
    targetVelocity (movingLaboratory p ∘ A) (movingU p ∘ A) (movingInv p ∘ A) v x=
    targetVelocity (movingLaboratory p ∘ B) (movingU p ∘ B) (movingInv p ∘ B) v x := by
  have L (i : Fin 5) : (fun q=>movingLaboratory p (A q) i)=ᶠ[𝓝 x]fun q=>movingLaboratory p (B q) i :=
    E.mono (fun q h=>congrArg (fun u=>movingLaboratory p u i) h)
  have U : movingU p ∘ A=ᶠ[𝓝 x]movingU p ∘ B := E.mono (fun q h=>congrArg (movingU p) h)
  apply Prod.ext
  · funext i
    exact congrArg (fun T : P→L[ℝ]ℝ=>T v) ((L i).fderiv_eq (𝕜:=ℝ))
  · change movingInv p (A x)*fderiv ℝ (movingU p ∘ A) x v=movingInv p (B x)*fderiv ℝ (movingU p ∘ B) x v
    have J := congrArg (fun T : P→L[ℝ]M3=>T v) (U.fderiv_eq (𝕜:=ℝ))
    exact congrArg₂ (·*·) (congrArg (movingInv p) E.eq_of_nhds) J

def actualHistoryInducedGram {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p : ChartParameters) (X : P→MovingInput) :
    P→P→P→ℝ :=
  inducedGram p.κ (movingLaboratory p ∘ X) (movingU p ∘ X) (movingInv p ∘ X)

private def actualHistoryTargetVel {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (p : ChartParameters)
    (A : P→MovingInput) (u q : P) : Tangent :=
  targetVelocity (movingLaboratory p ∘ A) (movingU p ∘ A) (movingInv p ∘ A) u q

theorem actual_prior_metric_is_true_next_Cauchy_trace
    (p : ChartParameters) (previous next : Equiv.Perm (Fin 3)) (prior : JointLift→MovingInput)
    (X : TX JointTransverse→MovingInput) (x u v : JointTransverse)
    (HA : AnalyticAt ℝ X (0,x))
    (HP : AnalyticAt ℝ prior (incomingParameterSlice next x))
    (FA : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X (0,x)))
    (Trace : (fun z=>X (0,z))=ᶠ[𝓝 x]actualIncomingPosition next prior) :
    actualHistoryInducedGram p X (stageSpatialDir u) (stageSpatialDir v) (0,x)=
      actualHistoryInducedGram p (priorNativeOnStage previous prior)
        (nativeStageHandoff previous next u) (nativeStageHandoff previous next v)
        (nativeStageHandoff previous next x) := by
  let P:=priorNativeOnStage previous prior
  let L:=nativeStageHandoff previous next
  let K : JointTransverse→L[ℝ]TX JointTransverse:=ContinuousLinearMap.inr ℝ ℝ JointTransverse
  have EX : ((movingLaboratory p ∘ X)∘K) = movingLaboratory p ∘ (X ∘ K):=rfl
  have EP : (nativeParameterChart previous).symm (L x)=incomingParameterSlice next x :=
    (nativeParameterChart previous).symm_apply_apply _
  have PA : AnalyticAt ℝ P (L x) :=
    AnalyticAt.comp (f:=⇑(nativeParameterChart previous).symm) (g:=prior) (EP.symm ▸ HP)
      ((nativeParameterChart previous).symm.analyticAt _)
  have P0 : P (L x)=X (0,x) := by
    have T:=Trace.eq_of_nhds
    rw [actual_sequential_position_is_native_prior_pullback previous next prior] at T
    exact T.symm
  have FP : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (P (L x)) := P0.symm ▸ FA
  have E : X ∘ K=ᶠ[𝓝 x]P ∘ L :=
    (actual_sequential_position_is_native_prior_pullback previous next prior) ▸ Trace
  have A1 := analytic_material_field_pulled_back HA FA
  have B1 := analytic_material_field_pulled_back PA FP
  have Q (w : JointTransverse) : actualHistoryTargetVel p X (stageSpatialDir w) (0,x)=actualHistoryTargetVel p P (L w) (L x) := by
    have U : actualHistoryTargetVel p (X ∘ K) w x=actualHistoryTargetVel p X (stageSpatialDir w) (0,x) := by
      have B := target_velocity_of_actual_history_pullback w (K.analyticAt x) A1
      rw [K.fderiv] at B
      exact B
    have V : actualHistoryTargetVel p (P ∘ L) w x=actualHistoryTargetVel p P (L w) (L x) := by
      have B := target_velocity_of_actual_history_pullback w (L.analyticAt x) B1
      rw [L.fderiv] at B
      exact B
    exact U.symm.trans ((actual_target_velocity_respects_position_germ p E w).trans V)
  change targetPair p.κ (actualHistoryTargetVel p X (stageSpatialDir u) (0,x)) (actualHistoryTargetVel p X (stageSpatialDir v) (0,x))=
    targetPair p.κ (actualHistoryTargetVel p P (L u) (L x)) (actualHistoryTargetVel p P (L v) (L x))
  rw [Q u,Q v]

#print axioms actual_sequential_position_is_native_prior_pullback
#print axioms actual_prior_metric_is_true_next_Cauchy_trace
end
end SAQG.Sections.Gravity.MaterialExterior
