import CK.TemporalLaunchNativeRankOrder
import CK.ActualTemporalOpenExistence
/-! Read the analytic splice in the actual temporal PDE's argument order,
on any fixed physical preparation. The frozen analytic joint history
is differentiated in the true spatial directions only. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open Set Filter Matrix ContinuousLinearMap
open scoped Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000

def freezeTemporalPosition (prior : JointLift→MovingInput) (k : PreparationParameters)
    (x : StageSpace) : MovingInput := actualIncomingPosition tOriginalOrder prior (x,k)

def freezeTemporalVelocity (p : ChartParameters) (prior : JointLift→MovingInput)
    (V : JointTransverse→FieldOffsets) (k : PreparationParameters) (x : StageSpace) : MovingInput :=
  nativeOrdinaryLaunchVelocity p (freezeTemporalPosition prior k x) timeSpacetimeRate (V (x,k))

private theorem fixed_stage_slice_fderiv (k : PreparationParameters) (x : StageSpace) :
    HasFDerivAt (fun z : StageSpace=>(z,k))
      (ContinuousLinearMap.inl ℝ StageSpace PreparationParameters) x := by
  simpa only [ContinuousLinearMap.inl_apply,Prod.add_def,add_zero,zero_add] using
    (ContinuousLinearMap.inl ℝ StageSpace PreparationParameters).hasFDerivAt (x:=x).add_const (0,k)

theorem original_native_frozen_position_and_velocity_analytic
    (p : ChartParameters) (prior : JointLift→MovingInput) (V : JointTransverse→FieldOffsets)
    (x : StageSpace) (k : PreparationParameters)
    (P : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder (x,k)))
    (V0 : AnalyticAt ℝ V (x,k))
    (F : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (freezeTemporalPosition prior k x))
    (D : (offsetDecodedMatrix p (freezeTemporalPosition prior k x)).det≠0) :
    AnalyticAt ℝ (freezeTemporalPosition prior k) x ∧ AnalyticAt ℝ (freezeTemporalVelocity p prior V k) x := by
  let I := actualIncomingPosition tOriginalOrder prior
  have A : AnalyticAt ℝ I (x,k) := actual_incoming_joint_position_is_analytic _ _ _ P
  have L : AnalyticAt ℝ (fun z : StageSpace=>(z,k)) x := analyticAt_id.prod analyticAt_const
  exact ⟨AnalyticAt.comp (f:=fun z : StageSpace=>(z,k)) A L,
    AnalyticAt.comp (f:=fun z : StageSpace=>(z,k))
      (actual_native_ordinary_launch_velocity_is_analytic p I V timeSpacetimeRate (x,k) A V0 F D) L⟩

theorem original_frozen_temporal_lower_reads_exact_splice
    (p : ChartParameters) (prior : JointLift→MovingInput) (V : JointTransverse→FieldOffsets)
    (y : ℝ) (k : PreparationParameters)
    (P : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder (angularCenter tOriginalOrder y,k)))
    (A : AnalyticAt ℝ (freezeTemporalVelocity p prior V k) (angularCenter tOriginalOrder y)) :
    let x:=angularCenter tOriginalOrder y
    let u:=freezeTemporalVelocity p prior V k
    let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs (x,k)
    ∃ m : Fin 3→MovingInput,
      temporalArgsLower (tInitialArgs (freezeTemporalPosition prior k) u y) =
      temporalNativeSwapLower {J with sRate:=u x,mixedSecond:=m} := by
  intro x u J
  let I:=actualIncomingPosition tOriginalOrder prior
  let f:=freezeTemporalPosition prior k
  let e:=temporalStages
  let C:=fun z : StageSpace=>(z,k)
  let w:=fun i=>measuredTemporalDirs (temporalNativeTangentialSwap i)
  have W (i : Fin 3) : w i=(e i,0) := by fin_cases i <;> rfl
  have IA : AnalyticAt ℝ I (C x) := actual_incoming_joint_position_is_analytic _ _ _ P
  have FA : AnalyticAt ℝ f x := IA.comp (analyticAt_id.prod analyticAt_const)
  have R (z : StageSpace) (i : Fin 3) (D : DifferentiableAt ℝ I (C z)) :
      fderiv ℝ f z (e i)=fderiv ℝ I (C z) (w i) := by
    unfold f freezeTemporalPosition
    rw [show (fun x=>actualIncomingPosition tOriginalOrder prior (x,k))=I∘C by rfl,
      (D.hasFDerivAt.comp z (fixed_stage_slice_fderiv k z)).fderiv,W]
    rfl
  have R₂ (i j : Fin 3) :
      fderiv ℝ (fun z=>fderiv ℝ f z (e j)) x (e i)=
      fderiv ℝ (fun z=>fderiv ℝ I z (w j)) (C x) (w i) := by
    let D : JointTransverse→MovingInput:=fun z=>fderiv ℝ I z (w j)
    have DA : AnalyticAt ℝ D (C x) :=
      ((ContinuousLinearMap.apply ℝ MovingInput (w j)).analyticAt _).comp IA.fderiv
    have T : Tendsto C (𝓝 x) (𝓝 (C x)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    have eq : (fun z=>fderiv ℝ f z (e j))=ᶠ[𝓝 x]D ∘ C :=
      (T.eventually IA.eventually_analyticAt).mono fun z h=>R z j h.differentiableAt
    rw [eq.fderiv_eq,(DA.differentiableAt.hasFDerivAt.comp x (fixed_stage_slice_fderiv k x)).fderiv]
    change fderiv ℝ D (C x) (e i,0)=fderiv ℝ D (C x) (w i)
    rw [W i]
  let U:=materialInitialExt e f u
  have HA : AnalyticAt ℝ (fun z=>fun i=>fderiv ℝ f z (e i)) x := by
    apply AnalyticAt.pi
    intro i
    exact ((ContinuousLinearMap.apply ℝ MovingInput (e i)).analyticAt _).comp FA.fderiv
  have UA : AnalyticAt ℝ U x := FA.prod (A.prod HA)
  have s2 (i j : Fin 3) : (fderiv ℝ U x (e i)).2.2 j=
      fderiv ℝ (fun z=>fderiv ℝ f z (e j)) x (e i) := by
    let L : Ext MovingInput (Fin 3)→L[ℝ]MovingInput :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>MovingInput) j).comp
      ((ContinuousLinearMap.snd ℝ MovingInput (Fin 3→MovingInput)).comp
        (ContinuousLinearMap.snd ℝ MovingInput (MovingInput×(Fin 3→MovingInput))))
    exact congrArg (fun D : StageSpace→L[ℝ]MovingInput=>D (e i))
      ((L.hasFDerivAt.comp x UA.differentiableAt.hasFDerivAt).fderiv).symm
  let M : Fin 3→MovingInput := fun i=>(fderiv ℝ U x (e (temporalNativeTangentialSwap i))).2.1
  have M0 (i : Fin 3) : M (temporalNativeTangentialSwap i)=(fderiv ℝ U x (e i)).2.1 := by
    have eq : temporalNativeTangentialSwap (temporalNativeTangentialSwap i)=i := Equiv.swap_apply_self _ _ _
    simp only [M,eq]
  refine ⟨M,?_⟩
  change LowerCKJet.mk (f x) (u x) (fun i=>fderiv ℝ f x (e i))
      (fun i j=>(fderiv ℝ U x (e i)).2.2 j) (fun i=>(fderiv ℝ U x (e i)).2.1) =
    LowerCKJet.mk (f x) (u x) (fun i=>fderiv ℝ I (C x) (w i))
      (fun i j=>fderiv ℝ (fun z=>fderiv ℝ I z (w j)) (C x) (w i))
      (fun i=>M (temporalNativeTangentialSwap i))
  rw [show (fun i=>fderiv ℝ f x (e i))=(fun i=>fderiv ℝ I (C x) (w i)) from
    funext fun i=>R x i IA.differentiableAt,
    show (fun i j=>(fderiv ℝ U x (e i)).2.2 j)=_ from
      funext fun i=>funext fun j=>(s2 i j).trans (R₂ i j),
    funext M0]

#print axioms original_native_frozen_position_and_velocity_analytic
#print axioms original_frozen_temporal_lower_reads_exact_splice
end
end SAQG.Sections.Gravity.MaterialExterior
