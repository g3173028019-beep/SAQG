import CK.TemporalInitialAxialDet
import CK.ActualSequentialFieldTrace

/-! The actual z velocity and the actual angular first and second
position jets pass through the z→x→t Cauchy handoff. In particular the
z column is not a temporal acceleration row. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1500000

private theorem first_native_linear_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F→MovingInput) (L : E→L[ℝ]F) (x a : E) (A : AnalyticAt ℝ f (L x)) :
    fderiv ℝ (f ∘ L) x a=fderiv ℝ f (L x) (L a) :=
  congrArg (fun D : E→L[ℝ]MovingInput=>D a)
    (A.differentiableAt.hasFDerivAt.comp x L.hasFDerivAt).fderiv

private theorem second_native_linear_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F→MovingInput) (L : E→L[ℝ]F) (x a : E) (A : AnalyticAt ℝ f (L x)) :
    fderiv ℝ (fun z=>fderiv ℝ (f ∘ L) z a) x a=
      fderiv ℝ (fun z=>fderiv ℝ f z (L a)) (L x) (L a) := by
  let B : F→MovingInput := fun z=>fderiv ℝ f z (L a)
  have EE : (fun z=>fderiv ℝ (f ∘ L) z a)=ᶠ[𝓝 x] B ∘ L :=
    (L.continuous.continuousAt.tendsto.eventually A.eventually_analyticAt).mono
      (fun v V=>first_native_linear_comp f L v a V)
  have BA : AnalyticAt ℝ B (L x) :=
    ((ContinuousLinearMap.apply ℝ MovingInput (L a)).analyticAt _).comp A.fderiv
  have eq := congrArg (fun D : E→L[ℝ]MovingInput=>D a) (EE.fderiv_eq (𝕜:=ℝ))
  exact eq.trans (first_native_linear_comp B L x a BA)

theorem original_incoming_temporal_Z_reads_original_measured_spatial_launch
    (p : ChartParameters) (priorX priorZ : JointLift→MovingInput)
    (k : PreparationParameters) (n : ℕ) (y : ℝ) :
    let x := (angularCenter tOriginalOrder y,k)
    let x₀ := (angularCenter xOriginalOrder y,k)
    let z₀ : TX JointTransverse := (0,(angularCenter zOriginalOrder y,k))
    let X:=priorNativeOnStage xOriginalOrder priorX
    let Z:=priorNativeOnStage zOriginalOrder priorZ
    let zy : TX JointTransverse:=stageSpatialDir (measuredTemporalDirs 2)
    let J:=actualIncomingTemporalLaunchJet priorX measuredTemporalDirs x
    AnalyticAt ℝ priorX (incomingParameterSlice tOriginalOrder x) →
    AnalyticAt ℝ priorZ (incomingParameterSlice xOriginalOrder x₀) →
    (fun a=>X (0,a))=ᶠ[𝓝 x₀] actualIncomingPosition xOriginalOrder priorZ →
    covectorP (movingActualMark p) (Z z₀,readPartial Z zy z₀)
      (readPartial Z evolutionAxis z₀)=sourceZLaunch n k.1 y →
    localJetQ (movingActualMark p)
      (actualHistoryAngularLower Z zy evolutionAxis z₀) (readPartial Z evolutionAxis z₀)=
        -deriv (sourceZLaunch n k.1) y →
    IncomingSpatialAxialLaunch p J n k.1 y := by
  intro x x₀ z₀ X Z zy J haX haZ trace sp sq
  let H := nativeStageHandoff xOriginalOrder tOriginalOrder
  have hx : H x=(0,x₀) := rfl
  have hz : H (measuredTemporalDirs 0)=stageSpatialDir (measuredTemporalDirs 0) := rfl
  have hy : H (measuredTemporalDirs 2)=zy := rfl
  have ax : AnalyticAt ℝ X (H x) := by
    have K : (nativeParameterChart xOriginalOrder).symm (H x)=incomingParameterSlice tOriginalOrder x :=
      (nativeParameterChart xOriginalOrder).symm_apply_apply _
    exact AnalyticAt.comp (f:=⇑(nativeParameterChart xOriginalOrder).symm) (K ▸ haX)
      ((nativeParameterChart xOriginalOrder).symm.analyticAt _)
  have ax₀ : AnalyticAt ℝ X (0,x₀) := hx ▸ ax
  have before : actualIncomingPosition tOriginalOrder priorX=X ∘ H :=
    actual_sequential_position_is_native_prior_pullback xOriginalOrder tOriginalOrder priorX
  have x0 : J.point=X (0,x₀) := by
    change actualIncomingPosition tOriginalOrder priorX x=_
    rw [before,Function.comp_apply,hx]
  have XZ : J.spatialRate 0=readPartial X (stageSpatialDir (measuredTemporalDirs 0)) (0,x₀) := by
    change fderiv ℝ (actualIncomingPosition tOriginalOrder priorX) x (measuredTemporalDirs 0)=_
    rw [before,first_native_linear_comp X H x _ ax,hx,hz]
    rfl
  have XY : J.spatialRate 2=readPartial X zy (0,x₀) := by
    change fderiv ℝ (actualIncomingPosition tOriginalOrder priorX) x (measuredTemporalDirs 2)=_
    rw [before,first_native_linear_comp X H x _ ax,hx,hy]
    rfl
  have XYY : J.spatialSecond 2 2=readPartial (readPartial X zy) zy (0,x₀) := by
    change fderiv ℝ (fun z=>fderiv ℝ (actualIncomingPosition tOriginalOrder priorX) z
      (measuredTemporalDirs 2)) x (measuredTemporalDirs 2)=_
    rw [before,second_native_linear_comp X H x _ ax,hx,hy]
    rfl
  let L:=nativeStageHandoff zOriginalOrder xOriginalOrder
  have lx : L x₀=z₀ := rfl
  have lz : L (measuredTemporalDirs 0)=evolutionAxis := rfl
  have ly : L (measuredTemporalDirs 2)=zy := rfl
  obtain ⟨A,B⟩:=actual_prior_angular_jet_is_true_next_Cauchy_trace zOriginalOrder xOriginalOrder
    priorZ X x₀ (measuredTemporalDirs 0) ax₀ haZ trace
  obtain ⟨_,C⟩:=actual_prior_angular_jet_is_true_next_Cauchy_trace zOriginalOrder xOriginalOrder
    priorZ X x₀ (measuredTemporalDirs 2) ax₀ haZ trace
  have D:=actual_prior_angular_second_is_true_next_Cauchy_trace zOriginalOrder xOriginalOrder
    priorZ X x₀ (measuredTemporalDirs 2) ax₀ haZ trace
  change X (0,x₀)=Z (L x₀) at A
  change readPartial X (stageSpatialDir (measuredTemporalDirs 0)) (0,x₀)=readPartial Z (L (measuredTemporalDirs 0)) (L x₀) at B
  change readPartial X zy (0,x₀)=readPartial Z (L (measuredTemporalDirs 2)) (L x₀) at C
  change readPartial (readPartial X zy) zy (0,x₀)=
    readPartial (readPartial Z (L (measuredTemporalDirs 2))) (L (measuredTemporalDirs 2)) (L x₀) at D
  rw [lx] at A
  rw [lx,lz] at B
  rw [lx,ly] at C D
  have JP := x0.trans A
  have JZ := XZ.trans B
  have JY := XY.trans C
  have JYY := XYY.trans D
  refine ⟨?_,?_⟩
  · rw [JP,JZ,JY]
    exact sp
  · change localJetQ (movingActualMark p) J.angular (J.spatialRate 0)=_
    simp only [localJetQ,LowerCKJet.angular,actualHistoryAngularLower] at sq ⊢
    rw [JP,JZ,JY,JYY]
    exact sq

#print axioms original_incoming_temporal_Z_reads_original_measured_spatial_launch
end
end SAQG.Sections.Gravity.MaterialExterior
