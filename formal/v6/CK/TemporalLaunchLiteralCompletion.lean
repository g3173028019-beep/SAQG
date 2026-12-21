import CK.TemporalLaunchOriginalUniformGate
import CK.TransferredQuietTemporalSpatialGerm
/-! Source choice for the completed launch: take the actual E3
reading of the literal quiet normalized temporal velocity before
continuing in δ. This is a measured physical scalar, not another
unknown field or an extra equation. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Quantum.MaterialRankClosure
open SAQG.Sections.Gravity.QuietMaterialReference (B₁ f₁)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap Metric
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 1024
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark actualCKMap

def quietTemporalReferenceSpacetime (z : JointTransverse) : Spacetime :=
  (0,z.1.1,z.1.2.1,z.1.2.2)

def quietTemporalReferenceLower (z : JointTransverse) : LowerCKJet :=
  quietFullCompletionJet (quietTemporalReferenceSpacetime z)

def quietTemporalReferenceControlLastReading (ref : Reference) (i : Fin 3) (y : ℝ) : ℝ :=
  targetPair ref.κ (quietPhysicalSeed ref i y) (quietPhysicalSeed ref 2 y)

def quietTemporalReferenceControls (ref : Reference) (z : JointTransverse) (i : Fin 3) : FieldOffsets :=
  actualContinuedQuietTemporalControl (physicalQuietParams ref ref.η) (quietTemporalReferenceLower z)
    (originalQuietTemporalCompletionField ref z) i (quietTemporalReferenceControlLastReading ref i z.1.2.2)

def literalQuietTemporalTrialOffsets (ref : Reference) (n : ℕ) (α β : ℝ) (z : JointTransverse) : FieldOffsets :=
  let p:=physicalQuietParams ref ref.η
  let Y:=quietHarmonicOffsetY n α β z.1.1 z.1.2.1 z.1.2.2 (quietTemporalReferenceControls ref z)
  quietNormalizedLaunchOffset p (quietTemporalReferenceLower z).point z.2.2.1 Y

def originalQuietTemporalLaunchCompletion (ref : Reference) (n : ℕ) (α β : ℝ) (z : JointTransverse) : ℝ :=
  actualCKMap (physicalQuietParams ref ref.η) (quietTemporalReferenceLower z)
    (originalQuietTemporalCompletionField ref z) (literalQuietTemporalTrialOffsets ref n α β z) 12

theorem original_quiet_temporal_launch_chosen_completion_has_exact_center_reading
    (ref : Reference) (prior : JointLift→MovingInput) (n : ℕ) (α β y : ℝ)
    (P : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder (quietTemporalCenter y)))
    (Q : nativeFrozenStage xOriginalOrder prior 0=ᶠ[𝓝 ((0:ℝ),angularCenter xOriginalOrder y)]quietXProfile) :
    let p:=physicalQuietParams ref ref.η
    let q:=quietTemporalCenter y
    let j:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs q
    originalQuietTemporalLaunchCompletion ref n α β q=
      actualCKMap p j (originalQuietTemporalCompletionField ref q) (timeOffsetAnchor p) 12 := by
  intro p q j
  have J : j={actualQuietCKJet y with sRate:=0}:=
    original_quiet_x_history_supplies_temporal_rank_jets prior y P Q
  have L : quietTemporalReferenceLower q=actualQuietCKJet y := by
    rfl
  have E : literalQuietTemporalTrialOffsets ref n α β q=timeOffsetAnchor p := by
    unfold literalQuietTemporalTrialOffsets
    change quietNormalizedLaunchOffset p _ 0 _=_
    simp [quietNormalizedLaunchOffset]
  unfold originalQuietTemporalLaunchCompletion
  rw [L,E,J]
  rw [actual_CK_map_entries,actual_CK_map_entries]
  rfl

theorem original_pure_quiet_temporal_literal_completion_fits_same_incoming_germ
    (ref : Reference) (S0 : SourceRange ref) (prior : JointLift→MovingInput)
    (k : PreparationParameters) (x : StageSpace) (n : ℕ) (hn : n≠0) (α β R : ℝ)
    (hR : 0<R) (hTube : ∀ u∈Ioo (-R) R,0<QuietMaterialReference.S ref.S0 u^2-ref.d^2)
    (P : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder (x,k)))
    (Q : nativeFrozenStage xOriginalOrder prior k=ᶠ[𝓝 (temporalIntoFrozenX x)]quietXProfile)
    (H : let p:=physicalQuietParams ref ref.η
      ∀ᶠ u : Spacetime in 𝓝 (quietTemporalReferenceSpacetime (x,k)),
        u.2.1∈Ioo (-R) R ∧ 0≤1-(B₁ p.S0 p.d u.2.1)^2-(f₁ p.S0 p.d u.2.1)^2 ∧
        AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (u,0))
    (M : let p:=physicalQuietParams ref ref.η
      let a:=(quietTemporalReferenceLower (x,k)).angular
      AnalyticAt ℝ (movingActualMark p) (a.q,a.qy))
    (D : (analyticCKMatrix (physicalQuietParams ref ref.η) (quietTemporalReferenceLower (x,k))
      (originalQuietTemporalCompletionField ref (x,k))).det≠0)
    (rad : let p:=physicalQuietParams ref ref.η
      let z : JointTransverse:=(x,k)
      let Y:=quietHarmonicOffsetY n α β x.1 x.2.1 x.2.2 (quietTemporalReferenceControls ref z)
      0≤1+k.2.1^2*targetPair p.κ
        (offsetTangentLinear p (quietTemporalReferenceLower z).point Y)
        (offsetTangentLinear p (quietTemporalReferenceLower z).point Y)) :
    let p:=physicalQuietParams ref ref.η
    let z : JointTransverse:=(x,k)
    let j:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs z
    literalTemporalLaunchRows p j (originalQuietTemporalCompletionField ref z)
      (literalQuietTemporalTrialOffsets ref n α β z)=
      actualTemporalLaunchPrescribed n α (originalQuietTemporalLaunchCompletion ref n α β) z := by
  intro p z j
  let q:=quietTemporalReferenceSpacetime z
  let J:=quietTemporalReferenceLower z
  let N:=originalQuietTemporalCompletionField ref z
  let v:=literalQuietTemporalTrialOffsets ref n α β z
  have E : j={J with sRate:=0}:=original_quiet_x_spatial_germ_supplies_full_temporal_launch_jet prior k x P Q
  have F := original_quiet_temporal_full_spatial_germ_fits_literal_Vepsilon p q R N n hn α β
    (fun i=>quietTemporalReferenceControlLastReading ref i x.2.2) S0.κpos S0.dpos.ne' S0.apos.ne'
    S0.compact_axial S0.compact_radius S0.mix hR hTube H M D k.2.1 rad
  have K : literalTemporalLaunchRows p j N v=literalTemporalLaunchRows p J N v := by
    rw [original_temporal_launch_is_literal_trial_velocity_rows,original_temporal_launch_is_literal_trial_velocity_rows,E]
    rfl
  exact K.trans F

#print axioms original_quiet_temporal_launch_chosen_completion_has_exact_center_reading
#print axioms original_pure_quiet_temporal_literal_completion_fits_same_incoming_germ
end
end SAQG.Sections.Gravity.MaterialExterior
