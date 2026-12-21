import CK.QuietTemporalFullGermFit
import CK.QuietPreviousTemporalUniform
/-! On the whole physical t=0 section, the chosen x-history's fixed
zero-δ quiet germ supplies the actual t-launch position, spatial
directions and spatial second derivatives. Passive ε and τ are
not inadvertently differentiated. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap Metric
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

def temporalIntoFrozenX (q : StageSpace) : TX StageSpace := (q.1,0,q.2.1,q.2.2)

private def physicalTemporalInclusion : StageSpace→L[ℝ]JointTransverse :=
  ContinuousLinearMap.inl ℝ StageSpace PreparationParameters

private theorem frozen_transverse_has_fderiv (k : PreparationParameters) (q : StageSpace) :
    HasFDerivAt (fun z : StageSpace=>(z,k)) physicalTemporalInclusion q := by
  simpa [physicalTemporalInclusion,Prod.add_def] using
    (physicalTemporalInclusion.hasFDerivAt (x:=q)).add_const ((0:StageSpace),k)

theorem original_temporal_slice_read_from_frozen_x (prior : JointLift→MovingInput)
    (k : PreparationParameters) (q : StageSpace) :
    actualIncomingPosition tOriginalOrder prior (q,k)=nativeFrozenStage xOriginalOrder prior k (temporalIntoFrozenX q) := by
  change prior (incomingParameterSlice tOriginalOrder (q,k))=
    prior (let r:=(nativeStageChart xOriginalOrder).symm (temporalIntoFrozenX q);((r.1,k),r.2))
  congr 1
  apply Prod.ext
  · apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · rfl
  · rfl

theorem original_quiet_x_spatial_germ_supplies_full_temporal_launch_jet
    (prior : JointLift→MovingInput) (k : PreparationParameters) (x : StageSpace)
    (P : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder (x,k)))
    (Q : nativeFrozenStage xOriginalOrder prior k=ᶠ[𝓝 (temporalIntoFrozenX x)]quietXProfile) :
    actualIncomingTemporalLaunchJet prior measuredTemporalDirs (x,k)=
      {quietFullCompletionJet (0,x.1,x.2.1,x.2.2) with sRate:=0} := by
  let X:=actualIncomingPosition tOriginalOrder prior
  let W : StageSpace→L[ℝ]MovingInput:=
    { toFun:=fun z=>((0,z.1,z.2.1,z.2.2),0)
      map_add':=by simp [Prod.add_def]
      map_smul':=by simp [Prod.smul_def] }
  let C : StageSpace→JointTransverse:=fun z=>(z,k)
  have A : AnalyticAt ℝ X (C x):=actual_incoming_joint_position_is_analytic _ _ _ P
  have CT : Continuous temporalIntoFrozenX := by unfold temporalIntoFrozenX; fun_prop
  have E : X ∘ C=ᶠ[𝓝 x]W := by
    have t:=Q.comp_tendsto (CT.continuousAt (x:=x)).tendsto
    filter_upwards [t] with z hz
    exact (original_temporal_slice_read_from_frozen_x prior k z).trans hz
  have H (q : StageSpace) (i : Fin 3) (D : DifferentiableAt ℝ X (C q)) :
      fderiv ℝ (X ∘ C) q (measuredTemporalSpatial i)=fderiv ℝ X (C q) (measuredTemporalDirs i) :=
    congrArg (fun L : StageSpace→L[ℝ]MovingInput=>L (measuredTemporalSpatial i))
      ((D.hasFDerivAt.comp q (frozen_transverse_has_fderiv k q)).fderiv)
  have G (i : Fin 3) : (fun q=>fderiv ℝ X (C q) (measuredTemporalDirs i))=ᶠ[𝓝 x]
      fun _=>W (measuredTemporalSpatial i) := by
    have CA : Continuous C := continuous_id.prodMk continuous_const
    have U : ∀ᶠ q in 𝓝 x,AnalyticAt ℝ X (C q):=
      CA.continuousAt.tendsto.eventually A.eventually_analyticAt
    filter_upwards [U,E.fderiv (𝕜:=ℝ)] with q h F
    exact (H q i h.differentiableAt).symm.trans
      (congrArg (fun L : StageSpace→L[ℝ]MovingInput=>L (measuredTemporalSpatial i))
        (F.trans W.fderiv))
  let J:=quietFullCompletionJet (0,x.1,x.2.1,x.2.2)
  have g1 (i : Fin 3) : fderiv ℝ X (C x) (measuredTemporalDirs i)=J.spatialRate i := by
    rw [(G i).eq_of_nhds]
    fin_cases i <;> rfl
  have g2 (i j : Fin 3) : fderiv ℝ (fun q=>fderiv ℝ X q (measuredTemporalDirs j)) (C x) (measuredTemporalDirs i)=0 := by
    let h : JointTransverse→MovingInput:=fun q=>fderiv ℝ X q (measuredTemporalDirs j)
    have hA : AnalyticAt ℝ h (C x):=((ContinuousLinearMap.apply ℝ MovingInput (measuredTemporalDirs j)).analyticAt _).comp A.fderiv
    have hF := (hA.differentiableAt.hasFDerivAt.comp x (frozen_transverse_has_fderiv k x)).fderiv
    have U : h ∘ C=ᶠ[𝓝 x]fun _=>W (measuredTemporalSpatial j):=G j
    have D := congrArg (fun L : StageSpace→L[ℝ]MovingInput=>L (measuredTemporalSpatial i))
      (hF.symm.trans (U.fderiv_eq (𝕜:=ℝ)))
    have D' : fderiv ℝ h (C x) (measuredTemporalDirs i)=
      fderiv ℝ (fun _ : StageSpace=>W (measuredTemporalSpatial j)) x (measuredTemporalSpatial i) := D
    rw [fderiv_const_apply] at D'
    exact D'
  have E0 : X (C x)=J.point:=E.eq_of_nhds
  change LowerCKJet.mk (X (C x)) 0
    (fun i=>fderiv ℝ X (C x) (measuredTemporalDirs i))
    (fun i j=>fderiv ℝ (fun q=>fderiv ℝ X q (measuredTemporalDirs j)) (C x) (measuredTemporalDirs i))
    (fun _=>0)={J with sRate:=0}
  rw [E0]
  have D1 : (fun i=>fderiv ℝ X (C x) (measuredTemporalDirs i))=J.spatialRate:=funext g1
  have D2 : (fun i j=>fderiv ℝ (fun q=>fderiv ℝ X q (measuredTemporalDirs j)) (C x) (measuredTemporalDirs i))=
      J.spatialSecond:=funext fun i=>funext (g2 i)
  rw [D1,D2]
  rfl

#print axioms original_temporal_slice_read_from_frozen_x
#print axioms original_quiet_x_spatial_germ_supplies_full_temporal_launch_jet
end
end SAQG.Sections.Gravity.MaterialExterior
