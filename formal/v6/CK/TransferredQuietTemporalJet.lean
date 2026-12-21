import CK.ActualTransferredLaunchFit
import Gravity.MaterialActualCKQuietRows
/-! Literal quiet x-history baseline and incoming temporal lower jets,
in the measured z,x,y order of the quiet source rank theorem. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 1024

def quietTemporalCenter (y : ℝ) : JointTransverse := ((0,0,y),0)

def measuredTemporalSpatial (i : Fin 3) : StageSpace := ![(0,1,0),(1,0,0),yStage] i
def measuredTemporalDirs (i : Fin 3) : JointTransverse := (measuredTemporalSpatial i,0)

private def freezeTemporalSlice : StageSpace→L[ℝ]JointTransverse := ContinuousLinearMap.inl ℝ StageSpace PreparationParameters

private def temporalIntoPriorX : StageSpace→L[ℝ]TX StageSpace where
  toFun x := (x.1,0,x.2.1,x.2.2)
  map_add' _ _ := by simp [Prod.add_def]
  map_smul' _ _ := by simp [Prod.smul_def]

private def quietSpatialEmbedding : StageSpace→L[ℝ]MovingInput := quietXProfile.comp temporalIntoPriorX

private theorem freeze_incoming_is_previous_native_profile (prior : JointLift→MovingInput) :
    actualIncomingPosition tOriginalOrder prior ∘ freezeTemporalSlice=
      nativeFrozenStage xOriginalOrder prior 0 ∘ temporalIntoPriorX := by
  funext q
  change prior (incomingParameterSlice tOriginalOrder (q,0))=
    prior (let r:=(nativeStageChart xOriginalOrder).symm (temporalIntoPriorX q);((r.1,0),r.2))
  congr 1
  apply Prod.ext
  · apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · rfl
  · rfl

private theorem freeze_temporal_zero_parameter_exact_position
    (prior : JointLift→MovingInput) (y : ℝ)
    (Q : nativeFrozenStage xOriginalOrder prior 0=ᶠ[𝓝 ((0:ℝ),angularCenter xOriginalOrder y)]quietXProfile) :
    actualIncomingPosition tOriginalOrder prior ∘ freezeTemporalSlice=ᶠ[𝓝 ((0,0,y):StageSpace)]quietSpatialEmbedding := by
  rw [freeze_incoming_is_previous_native_profile]
  have B : Tendsto temporalIntoPriorX (𝓝 ((0,0,y):StageSpace)) (𝓝 ((0:ℝ),angularCenter xOriginalOrder y)) :=
    temporalIntoPriorX.continuous.continuousAt.tendsto
  exact Q.comp_tendsto B

theorem original_quiet_x_history_supplies_temporal_rank_jets
    (prior : JointLift→MovingInput) (y : ℝ)
    (P : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder (quietTemporalCenter y)))
    (Q : nativeFrozenStage xOriginalOrder prior 0=ᶠ[𝓝 ((0:ℝ),angularCenter xOriginalOrder y)]quietXProfile) :
    actualIncomingTemporalLaunchJet prior measuredTemporalDirs (quietTemporalCenter y)=
      {actualQuietCKJet y with sRate:=0} := by
  let x : StageSpace:=(0,0,y)
  let K:=freezeTemporalSlice
  let X:=actualIncomingPosition tOriginalOrder prior
  let W:=quietSpatialEmbedding
  have A : AnalyticAt ℝ X (K x):=actual_incoming_joint_position_is_analytic _ _ _ P
  have E : X ∘ K=ᶠ[𝓝 x]W := freeze_temporal_zero_parameter_exact_position prior y Q
  have H (q : StageSpace) (i : Fin 3) (D : DifferentiableAt ℝ X (K q)) :
      fderiv ℝ (X ∘ K) q (measuredTemporalSpatial i)=fderiv ℝ X (K q) (measuredTemporalDirs i) :=
    congrArg (fun L : StageSpace→L[ℝ]MovingInput=>L (measuredTemporalSpatial i))
      ((D.hasFDerivAt.comp q K.hasFDerivAt).fderiv)
  have G (i : Fin 3) : (fun q=>fderiv ℝ X (K q) (measuredTemporalDirs i))=ᶠ[𝓝 x]
      fun _=>W (measuredTemporalSpatial i) := by
    have U : ∀ᶠ q in 𝓝 x,AnalyticAt ℝ X (K q):=
      K.continuous.continuousAt.tendsto.eventually A.eventually_analyticAt
    filter_upwards [U,E.fderiv (𝕜:=ℝ)] with q h F
    exact (H q i h.differentiableAt).symm.trans
      (congrArg (fun L : StageSpace→L[ℝ]MovingInput=>L (measuredTemporalSpatial i))
        (F.trans W.fderiv))
  have g1 (i : Fin 3) : fderiv ℝ X (K x) (measuredTemporalDirs i)=(actualQuietCKJet y).spatialRate i := by
    rw [(G i).eq_of_nhds]
    fin_cases i <;> rfl
  have g2 (i j : Fin 3) : fderiv ℝ (fun q=>fderiv ℝ X q (measuredTemporalDirs j)) (K x) (measuredTemporalDirs i)=0 := by
    let h : JointTransverse→MovingInput:=fun q=>fderiv ℝ X q (measuredTemporalDirs j)
    have hA : AnalyticAt ℝ h (K x):=((ContinuousLinearMap.apply ℝ MovingInput (measuredTemporalDirs j)).analyticAt _).comp A.fderiv
    have hF := (hA.differentiableAt.hasFDerivAt.comp x K.hasFDerivAt).fderiv
    have U : h ∘ K=ᶠ[𝓝 x]fun _=>W (measuredTemporalSpatial j):=G j
    have D := congrArg (fun L : StageSpace→L[ℝ]MovingInput=>L (measuredTemporalSpatial i))
      (hF.symm.trans (U.fderiv_eq (𝕜:=ℝ)))
    have D' : fderiv ℝ h (K x) (measuredTemporalDirs i)=
      fderiv ℝ (fun _ : StageSpace=>W (measuredTemporalSpatial j)) x (measuredTemporalSpatial i) := D
    rw [fderiv_const_apply] at D'
    exact D'
  have E0 : X (K x)=(actualQuietCKJet y).point:=E.eq_of_nhds
  change LowerCKJet.mk (X (K x)) 0
    (fun i=>fderiv ℝ X (K x) (measuredTemporalDirs i))
    (fun i j=>fderiv ℝ (fun q=>fderiv ℝ X q (measuredTemporalDirs j)) (K x) (measuredTemporalDirs i))
    (fun _=>0)=_
  rw [E0]
  have D1 : (fun i=>fderiv ℝ X (K x) (measuredTemporalDirs i))=(actualQuietCKJet y).spatialRate:=funext g1
  have D2 : (fun i j=>fderiv ℝ (fun q=>fderiv ℝ X q (measuredTemporalDirs j)) (K x) (measuredTemporalDirs i))=
      (actualQuietCKJet y).spatialSecond:=funext fun i=>funext (g2 i)
  rw [D1,D2]
  rfl

#print axioms original_quiet_x_history_supplies_temporal_rank_jets
end
end SAQG.Sections.Gravity.MaterialExterior
