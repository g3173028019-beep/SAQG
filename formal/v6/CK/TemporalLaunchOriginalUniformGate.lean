import CK.TemporalLaunchPhysicalReadback
import Gravity.MaterialCKRingSeedAnalytics
/-! Original temporal launch data on the transferred native x-history.
The selection uses the literal E3 completion, actual Gram/P/Q rows,
and the source-radius wake; no supplied solved initial velocity or
nonsingular launch differential is retained. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap Metric
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark analyticCKMatrix

def originalQuietTemporalCompletionField (ref : Reference) (z : JointTransverse) : Tangent :=
  quietPhysicalSeed ref 2 z.1.2.2

private theorem temporal_rest_offset_returns (p : ChartParameters) :
    originalRegisteredOffsetTwist (timeOffsetAnchor p)=timeOffsetAnchor p := by
  funext i
  fin_cases i <;> simp [originalRegisteredOffsetTwist,registeredDeckOffsets,timeOffsetAnchor]

private theorem actual_original_completion_analytic (ref : Reference) (S : SourceRange ref)
    (x : JointTransverse) : AnalyticTangent (originalQuietTemporalCompletionField ref) x := by
  have A : AnalyticAt ℝ (fun q : JointTransverse=>q.1.2.2) x :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have B:=original_all_quiet_physical_seeds_analytic ref S 2 x.1.2.2
  exact ⟨fun i=>AnalyticAt.comp (f:=fun q : JointTransverse=>q.1.2.2)
      (g:=fun y=>(quietPhysicalSeed ref 2 y).1 i) (B.1 i) A,
    AnalyticAt.comp (f:=fun q : JointTransverse=>q.1.2.2) (g:=fun y=>(quietPhysicalSeed ref 2 y).2) B.2 A⟩

theorem original_actual_transferred_t_launch_on_uniform_native_tube
    (ref : Reference) (S : SourceRange ref) (prior : JointLift→MovingInput)
    (n : ℕ) (hn : n≠0) (α : ℝ) (c : JointTransverse→ℝ) (r₀ : ℝ) (rPos : 0<r₀)
    (Q0 : ∀ y,nativeFrozenStage xOriginalOrder prior 0=ᶠ[𝓝 ((0:ℝ),angularCenter xOriginalOrder y)]quietXProfile)
    (C0 : ∀ y,let p:=physicalQuietParams ref ref.η
      let x:=quietTemporalCenter y
      let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs x
      c x=actualCKMap p J (originalQuietTemporalCompletionField ref x) (timeOffsetAnchor p) 12)
    (CA : ∀ y,AnalyticAt ℝ c (quietTemporalCenter y))
    (CD : ∀ x,c (nextCauchyAngularDeck x)=c x)
    (H : ∀ q : TemporalLaunchLateral×ℝ,q.1∈ball 0 r₀ →
      let p:=physicalQuietParams ref ref.η
      let x:=temporalLaunchCoordinates q
      let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs x
      AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder x) ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) J.point ∧
      AnalyticAt ℝ (movingActualMark p) (J.point,J.spatialRate 2) ∧
      ((fun z=>actualIncomingPosition tOriginalOrder prior (nextCauchyAngularDeck z))=ᶠ[𝓝 x]
        fun z=>registeredDeck (actualIncomingPosition tOriginalOrder prior z)) ∧
      (∀ v,DeckLowerAdmissibility p (launchRowsAtVelocity p J v))) :
    let p:=physicalQuietParams ref ref.η
    ∃ ρ > (0:ℝ), ∃ V : (TemporalLaunchLateral×ℝ)→FieldOffsets,
      ∀ q∈ball (0:TemporalLaunchLateral) ρ×ˢ(univ:Set ℝ),
        let x:=temporalLaunchCoordinates q
        let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs x
        AnalyticAt ℝ V q ∧
        literalTemporalLaunchRows p J (originalQuietTemporalCompletionField ref x) (V q)=
          actualTemporalLaunchPrescribed n α c x ∧
        (q.1=0→V q=timeOffsetAnchor p) ∧
        V (ParameterCircle.deck q)=originalRegisteredOffsetTwist (V q) := by
  intro p
  let N:=originalQuietTemporalCompletionField ref
  let B:=fun _ : ℝ=>timeOffsetAnchor p
  let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs
  have A (y : ℝ) :
      let x:=quietTemporalCenter y
      let j:=J x
      AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder x) ∧
      AnalyticTangent N x ∧ AnalyticAt ℝ c x ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point ∧
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2) ∧
      literalTemporalLaunchRows p j (N x) (B y)=actualTemporalLaunchPrescribed n α c x ∧
      (analyticCKMatrix p (launchRowsAtVelocity p j (B y)) (N x)).det≠0 := by
    intro x j
    have H0:=H ((0:TemporalLaunchLateral),y) (mem_ball_self rPos)
    change AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder x) ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point ∧
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2) ∧ _ at H0
    obtain ⟨P,F,M,_⟩:=H0
    have T := original_actual_transferred_t_launch_seed_fits_and_is_regular (quietRefAt ref y)
      (original_quiet_ring_ref_range ref S y) prior P (Q0 y) n hn α
    have N0 : N x=actualQuietCompletion (quietRefAt ref y) ref.η := rfl
    change literalTemporalLaunchRows p j (N x) (B y)=
      originalTemporalLaunchTarget n 0 α 0 y (actualCKMap p j (N x) (B y) 12) ∧
      (analyticCKMatrix p (launchRowsAtVelocity p j (B y)) (N x)).det≠0 ∧ _ at T
    have C : actualTemporalLaunchPrescribed n α c x=
        originalTemporalLaunchTarget n 0 α 0 y (actualCKMap p j (N x) (B y) 12) := by
      change originalTemporalLaunchTarget n 0 α 0 y (c x)=_
      rw [C0 y]
    exact ⟨P,actual_original_completion_analytic ref S x,CA y,F,M,T.1.trans C.symm,T.2.1⟩
  have D (q : TemporalLaunchLateral×ℝ) (hq : q.1∈ball 0 r₀) (v : FieldOffsets) :
      let T:=temporalLaunchCoordinates
      literalTemporalLaunchRows p (J (T (ParameterCircle.deck q))) (N (T (ParameterCircle.deck q)))
        (originalRegisteredOffsetTwist v)=literalTemporalLaunchRows p (J (T q)) (N (T q)) v := by
    intro T
    obtain ⟨P,_,_,Q,DL⟩:=H q hq
    rw [original_temporal_launch_coordinates_carry_angular_deck]
    have NP : N (nextCauchyAngularDeck (T q))=physicalDeckTangent (N (T q)):=
      original_quiet_source_three_seeds_literal_deck ref 2 (T q).1.2.2
    exact original_actual_transferred_temporal_launch_rows_respect_seam p prior measuredTemporalDirs N (T q) v
      (actual_incoming_joint_position_is_analytic tOriginalOrder prior (T q) P) Q NP (DL v)
  have R (q : TemporalLaunchLateral×ℝ) (_ : q.1∈ball 0 r₀) :
      actualTemporalLaunchPrescribed n α c (temporalLaunchCoordinates (ParameterCircle.deck q))=
        actualTemporalLaunchPrescribed n α c (temporalLaunchCoordinates q) := by
    rw [original_temporal_launch_coordinates_carry_angular_deck]
    exact original_temporal_launch_prescribed_returns n α c _ (CD _)
  exact original_actual_temporal_recalibration_on_open_measured_tube p prior N n hn α c B r₀ rPos
    continuous_const A D R (fun _=>(temporal_rest_offset_returns p).symm)

#print axioms original_actual_transferred_t_launch_on_uniform_native_tube
end
end SAQG.Sections.Gravity.MaterialExterior
