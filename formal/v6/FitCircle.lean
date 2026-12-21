import StageTrace
import CK.TemporalLaunchOriginalLiteralBranch
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1500000
set_option autoImplicit false

open SAQG.Quantum.CompactReference Metric
set_option synthInstance.maxSize 1024
attribute [local irreducible] movingU movingInv movingLaboratory movingActualMark
def FittedCircle (ref : Reference) (n : ℕ) (α β : ℝ) (prior : JointLift→MovingInput)
    (V : JointTransverse→FieldOffsets) (r : ℝ) : Prop :=
  0<r ∧ ∀ k : PreparationParameters, ‖k‖<r→∀ y:ℝ,
    let b := axis tOriginalOrder k y
    FittedAt ref n k y prior V (originalQuietTemporalCompletionField ref b) α
      (originalQuietTemporalLaunchCompletion ref n α β b)

theorem build_fitted_circle
    (ref : Reference) (S : SourceRange ref) (prior : JointLift→MovingInput)
    (n : ℕ) (hn : n≠0) (α β r₀ : ℝ) (rPos : 0<r₀)
    (Q0 : ∀ y,nativeFrozenStage xOriginalOrder prior 0=ᶠ[𝓝 ((0:ℝ),angularCenter xOriginalOrder y)]quietXProfile)
    (H : ∀ q : TemporalLaunchLateral×ℝ,q.1∈ball 0 r₀ →
      let p:=physicalQuietParams ref ref.η
      let x:=temporalLaunchCoordinates q
      let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs x
      AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder x) ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) J.point ∧
      AnalyticAt ℝ (movingActualMark p) (J.point,J.spatialRate 2) ∧
      ((fun z=>actualIncomingPosition tOriginalOrder prior (nextCauchyAngularDeck z))=ᶠ[𝓝 x]
        fun z=>registeredDeck (actualIncomingPosition tOriginalOrder prior z)) ∧
      (∀ v,DeckLowerAdmissibility p (launchRowsAtVelocity p J v)))
    (QH : ∀ q : TemporalLaunchLateral×ℝ,q.1∈ball 0 r₀ →
      let p:=physicalQuietParams ref ref.η
      let x:=temporalLaunchCoordinates q
      let J:=quietTemporalReferenceLower x
      DeckLowerAdmissibility p J ∧ (analyticCKMatrix p J (originalQuietTemporalCompletionField ref x)).det≠0)
    (rank : ∀ k : PreparationParameters,‖k‖<r₀→∀ y:ℝ,
      let p:=physicalQuietParams ref ref.η
      let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs (axis tOriginalOrder k y)
      (offsetDecodedMatrix p J.point).det≠0) :
    ∃ r V, FittedCircle ref n α β prior V r := by
  obtain ⟨ρ,hρ,V,fit⟩:=original_actual_t_launch_on_transferred_x_with_literal_completion ref S prior n hn α β r₀ rPos Q0 H QH
  let T:=temporalLaunchCoordinates
  refine ⟨min r₀ ρ,V ∘ T.symm,lt_min rPos hρ,?_⟩
  intro k hk y b
  let q : TemporalLaunchLateral×ℝ:=(((0,0),k),y)
  have eq : T q=b := rfl
  have hnq : ‖q.1‖<min r₀ ρ := by
    change ‖((0:ℝ×ℝ),k)‖<_
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact hk
  have h:=H q (mem_ball_zero_iff.mpr (lt_of_lt_of_le hnq (min_le_left _ _)))
  obtain ⟨av,fv,_⟩:=fit q ⟨mem_ball_zero_iff.mpr (lt_of_lt_of_le hnq (min_le_right _ _)),mem_univ _⟩
  have inv : T.symm b=q := T.symm_apply_eq.mpr eq.symm
  refine ⟨?_,h.2.1,rank k (lt_of_lt_of_le hk (min_le_left _ _)) y,h.2.2.1,?_⟩
  · exact AnalyticAt.comp (f:=T.symm) (show AnalyticAt ℝ V (T.symm b) from inv.symm ▸ av) (T.symm.analyticAt _)
  · change literalTemporalLaunchRows _ _ _ (V (T.symm b))=_
    rw [inv]
    exact fv
#print axioms build_fitted_circle
end
end SAQG.Sections.Gravity.MaterialExterior
