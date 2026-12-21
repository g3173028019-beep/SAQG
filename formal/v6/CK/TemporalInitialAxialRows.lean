import CK.TemporalLaunchPhysicalReadback
import CK.TemporalLaunchFrozenNativeJet
import CK.ActualTemporalNativeCutReadout
import Gravity.Section09ActualCorrectionMovingMark
import Gravity.MaterialCore

/-! Literal equation lift:axial on the actual controlled temporal cut.
The t-column is read from the original fitted velocity; the z-column
must be supplied by the incoming spatial launch, not by the temporal
principal matrix or by fourth-time control. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1550000

def nativeTemporalAxialFrame : Fin 4→TX StageSpace :=
  Fin.cases evolutionAxis (fun i=>transverseAxis (temporalStages i))

/-- The varying-history Q uses the same angular lower jet as the actual
CK mark row; the mixed entry is not used by this covector. -/
theorem original_actual_moving_axial_covectors_match_temporal_lower
    (p : ChartParameters) (X : TX StageSpace→MovingInput) (a : TX StageSpace)
    (A : AnalyticAt ℝ X a)
    (M : AnalyticAt ℝ (movingActualMark p)
      ((actualTemporalLowerJet temporalStages X a).point,(actualTemporalLowerJet temporalStages X a).spatialRate 2)) :
    let j:=actualTemporalLowerJet temporalStages X a
    actualMovingMarkP p X (nativeTemporalAxialFrame 3) a =
      covectorP (movingActualMark p) (j.point,j.spatialRate 2) ∧
    actualMovingMarkQ p X (nativeTemporalAxialFrame 3) a =
      localJetQ (movingActualMark p) j.angular := by
  intro j
  refine ⟨rfl,?_⟩
  let d:=nativeTemporalAxialFrame 3
  let Z:=actualMovingMarkJet X d
  let L : ((MovingInput×MovingInput)→L[ℝ]ℝ)→L[ℝ](MovingInput→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ MovingInput (MovingInput×MovingInput) ℝ).flip
      (ContinuousLinearMap.inr ℝ MovingInput MovingInput)
  have P : AnalyticAt ℝ (covectorP (movingActualMark p)) (Z a) :=
    (L.analyticAt _).comp M.fderiv
  have V : DifferentiableAt ℝ (fun b=>readPartial X d b) a :=
    (original_ck_partial_analytic A d).differentiableAt
  have D := A.differentiableAt.hasFDerivAt.prodMk V.hasFDerivAt
  have JD : fderiv ℝ Z a d=(j.spatialRate 2,j.spatialSecond 2 2) := by
    exact congrArg (fun T : TX StageSpace→L[ℝ](MovingInput×MovingInput)=>T d) D.fderiv
  have R := (P.differentiableAt.hasFDerivAt.comp a D).fderiv
  change covectorS (movingActualMark p) (Z a)-
    fderiv ℝ (covectorP (movingActualMark p) ∘ Z) a d =
    covectorS (movingActualMark p) (Z a)-
      fderiv ℝ (covectorP (movingActualMark p)) (Z a) (j.spatialRate 2,j.spatialSecond 2 2)
  rw [R,ContinuousLinearMap.comp_apply]
  rfl

theorem original_controlled_temporal_axial_rows_on_cut
    (p : ChartParameters) (prior : JointLift→MovingInput) (V : JointTransverse→FieldOffsets)
    (N : Tangent) (k : PreparationParameters) (n : ℕ) (hn : n≠0) (α c y : ℝ)
    (X : TX StageSpace→MovingInput) :
    let x:=angularCenter tOriginalOrder y
    let a : TX StageSpace:=(0,x)
    let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs (x,k)
    let v₀:=freezeTemporalVelocity p prior V k
    let A₀:=freezeTemporalPosition prior k
    AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder (x,k)) →
    AnalyticAt ℝ v₀ x →
    AnalyticAt ℝ X a →
    (fun z=>X (0,z))=ᶠ[𝓝 x] A₀ →
    (fun z=>readPartial X evolutionAxis (0,z))=ᶠ[𝓝 x] v₀ →
    AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) J.point →
    (offsetDecodedMatrix p J.point).det≠0 →
    AnalyticAt ℝ (movingActualMark p) (J.point,J.spatialRate 2) →
    literalTemporalLaunchRows p J N (V (x,k))=originalTemporalLaunchTarget n k.2.1 α 0 y c →
    let d:=nativeTemporalAxialFrame
    let P:=actualMovingMarkP p X (d 3) a
    let Q:=actualMovingMarkQ p X (d 3) a
    let Xt:=fderiv ℝ X a (d 0)
    let Xz:=fderiv ℝ X a (d 2)
    P Xt=sourceTLaunch n k.2.1 α 0 y ∧
    Q Xt=k.2.1*Real.sin ((n:ℝ)*y) ∧
    P Xz=covectorP (movingActualMark p) (J.point,J.spatialRate 2) (J.spatialRate 0) ∧
    Q Xz=localJetQ (movingActualMark p) J.angular (J.spatialRate 0) := by
  intro x a J v₀ A₀ hp hv ha hX hV hf hd hm fit d P Q Xt Xz
  obtain ⟨m,J₀⟩ := original_frozen_temporal_lower_reads_exact_splice p prior V y k hp hv
  have cut := original_temporal_native_trace_determines_lower_jet X A₀ v₀ y ha hX hV
  have E : actualTemporalLowerJet temporalStages X a=
      temporalNativeSwapLower {J with sRate:=v₀ x,mixedSecond:=m} := cut.trans J₀
  have at0 : temporalNativeTangentialSwap 1=0 := rfl
  have at2 : temporalNativeTangentialSwap 2=2 := rfl
  have ep : (actualTemporalLowerJet temporalStages X a).point=J.point := by
    have B:=congrArg LowerCKJet.point E
    simpa only [temporalNativeSwapLower] using B
  have ey : (actualTemporalLowerJet temporalStages X a).spatialRate 2=J.spatialRate 2 := by
    have B:=congrArg (fun j : LowerCKJet=>j.spatialRate 2) E
    simpa only [temporalNativeSwapLower,at2] using B
  have eyy : (actualTemporalLowerJet temporalStages X a).spatialSecond 2 2=J.spatialSecond 2 2 := by
    have B:=congrArg (fun j : LowerCKJet=>j.spatialSecond 2 2) E
    simpa only [temporalNativeSwapLower,at2] using B
  have et : Xt=v₀ x := congrArg LowerCKJet.sRate E
  have ez : Xz=J.spatialRate 0 := by
    have B:=congrArg (fun j : LowerCKJet=>j.spatialRate 1) E
    simp only [temporalNativeSwapLower,at0] at B
    change fderiv ℝ X a (transverseAxis (temporalStages 1))=J.spatialRate 0 at B
    change fderiv ℝ X a (d 2)=_
    rw [show d 2=transverseAxis (temporalStages 1) from rfl]
    exact B
  have hM : AnalyticAt ℝ (movingActualMark p) ((actualTemporalLowerJet temporalStages X a).point,
      (actualTemporalLowerJet temporalStages X a).spatialRate 2) := by rwa [ep,ey]
  have R := original_actual_moving_axial_covectors_match_temporal_lower p X a ha hM
  have P' : P=covectorP (movingActualMark p) (J.point,J.spatialRate 2) :=
    R.1.trans (by rw [ep,ey])
  have Q' : Q=localJetQ (movingActualMark p) J.angular := by
    refine R.2.trans ?_
    unfold localJetQ LowerCKJet.angular
    rw [ep,ey,eyy]
  have K:=original_temporal_native_launch_reads_every_propagated_initial_row p J N (V (x,k))
    n k.2.1 α 0 y c hf hd hm fit
  refine ⟨?_,?_,?_,?_⟩
  · rw [P',et]
    exact K.2.2.2.2.1
  · rw [Q',et]
    have B : localJetQ (movingActualMark p) J.angular (v₀ x)=
        -deriv (sourceTLaunch n k.2.1 α 0) y := K.2.2.2.2.2.1
    rw [B,(original_actual_source_launch_derivatives n hn k.1 k.2.1 α 0 y).2.deriv]
    ring
  · rw [P',ez]
  · rw [Q',ez]

#print axioms original_actual_moving_axial_covectors_match_temporal_lower
#print axioms original_controlled_temporal_axial_rows_on_cut
end
end SAQG.Sections.Gravity.MaterialExterior
