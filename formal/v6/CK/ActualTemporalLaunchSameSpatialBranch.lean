import CK.ActualTemporalLaunchSameBranch
/-! The recalibrated true temporal launch cannot drift to another
nearby root of the quadratic row on the quiet-amplitude slice.
Comparison is on the actual transferred position and uses the
measured invertible differential, not arbitrary branches. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 1024
attribute [local irreducible] literalTemporalLaunchRows analyticCKMatrix

def temporalQuietSpatialAmplitudeSlice (q : StageSpace×ℝ) : JointTransverse := (q.1,(0,q.2,0,0))

theorem original_temporal_recalibration_keeps_same_full_quiet_spatial_branch
    (p : ChartParameters) (prior : JointLift→MovingInput) (N : JointTransverse→Tangent)
    (n : ℕ) (α : ℝ) (completion : JointTransverse→ℝ)
    (y : ℝ) (V : JointTransverse→FieldOffsets) (W : StageSpace×ℝ→FieldOffsets)
    (A : let q:=quietTemporalCenter y
      let j:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs q
      AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder q) ∧
      AnalyticTangent N q ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point ∧
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2) ∧
      (analyticCKMatrix p (launchRowsAtVelocity p j (timeOffsetAnchor p)) (N q)).det≠0)
    (V0 : V (quietTemporalCenter y)=timeOffsetAnchor p)
    (VA : ContinuousAt V (quietTemporalCenter y))
    (W0 : W ((0,0,y),0)=timeOffsetAnchor p) (WA : ContinuousAt W ((0,0,y),0))
    (VF : ∀ᶠ q in 𝓝 (quietTemporalCenter y),
      literalTemporalLaunchRows p (actualIncomingTemporalLaunchJet prior measuredTemporalDirs q) (N q) (V q)=
        actualTemporalLaunchPrescribed n α completion q)
    (WF : ∀ᶠ ε : StageSpace×ℝ in 𝓝 (((0,0,y),0):StageSpace×ℝ),
      let q:=temporalQuietSpatialAmplitudeSlice ε
      literalTemporalLaunchRows p (actualIncomingTemporalLaunchJet prior measuredTemporalDirs q) (N q) (W ε)=
        actualTemporalLaunchPrescribed n α completion q) :
    (fun ε=>V (temporalQuietSpatialAmplitudeSlice ε))=ᶠ[𝓝 (((0,0,y),0):StageSpace×ℝ)]W := by
  let x:=quietTemporalCenter y
  let j:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs
  let f : JointTransverse×FieldOffsets→FieldOffsets:=fun q=>literalTemporalLaunchRows p (j q.1) (N q.1) q.2
  let v:=timeOffsetAnchor p
  obtain ⟨Pa,Na,Fa,Ma,R⟩:=A
  have F : AnalyticAt ℝ f (x,v):=
    original_actual_transferred_temporal_launch_jointly_analytic p prior measuredTemporalDirs N x v Pa Na Fa Ma
  obtain ⟨D,HD⟩:=original_temporal_launch_differential_is_a_continuous_equivalence p (j x) (N x) v R
  let U : FieldOffsets→L[ℝ] JointTransverse×FieldOffsets:=ContinuousLinearMap.inr ℝ _ _
  have L : HasFDerivAt (fun w : FieldOffsets=>(x,w)) U v := by
    simpa [U] using (U.hasFDerivAt (x:=v)).const_add (x,0)
  have H : (fderiv ℝ f (x,v)).comp U=D.toContinuousLinearMap :=
    (F.differentiableAt.hasFDerivAt.comp v L).fderiv.symm.trans HD.fderiv
  obtain ⟨O,H0,I⟩:=actual_launch_row_local_injection f x v D F H
  let k:=temporalQuietSpatialAmplitudeSlice
  let x0 : StageSpace×ℝ:=((0,0,y),0)
  have K0 : k x0=x := rfl
  have C : Continuous k := by unfold k temporalQuietSpatialAmplitudeSlice;fun_prop
  have K : Tendsto k (𝓝 x0) (𝓝 x) := K0 ▸ C.continuousAt.tendsto
  have TV : Tendsto (fun ε=>(k ε,V (k ε))) (𝓝 x0) (𝓝 (x,v)) := by
    have F : Tendsto (fun ε=>V (k ε)) (𝓝 x0) (𝓝 (V x)) := VA.tendsto.comp K
    have E : V x=v:=V0
    rw [E] at F
    simpa only [nhds_prod_eq] using K.prodMk F
  have TW : Tendsto (fun ε=>(k ε,W ε)) (𝓝 x0) (𝓝 (x,v)) := by
    have F : Tendsto W (𝓝 x0) (𝓝 (W x0)):=WA.tendsto
    have E : W x0=v:=W0
    rw [E] at F
    simpa only [nhds_prod_eq] using K.prodMk F
  filter_upwards [TV.eventually H0,TW.eventually H0,K.eventually VF,WF] with ε a b g h
  exact congrArg Prod.snd (I a b (Prod.ext rfl (g.trans h.symm)))

#print axioms original_temporal_recalibration_keeps_same_full_quiet_spatial_branch
end
end SAQG.Sections.Gravity.MaterialExterior
