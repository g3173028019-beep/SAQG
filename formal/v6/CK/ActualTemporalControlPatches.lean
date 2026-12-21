import CK.ActualTemporalControlJoint

/-! Measured compact-ring patches for one genuinely analytic family of
all small quadratic controls. This construction does not take one
existence hypothesis per control, nor choose a separate radius per
control. The exact period matching of its native Cauchy data is a
separate registered extension theorem. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder ParameterCircle
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open Set Filter Matrix Metric
open scoped Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 3000000
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark analyticCKMatrix
set_option synthInstance.maxSize 1024

def temporalCompactAngle (y : ℝ) : JointTransverse := (angularCenter tOriginalOrder y,0)

def temporalCompactRing : Set ℝ := Icc 0 (2*Real.pi)

def physicalTemporalPoint (a : JointArgs (Fin 3)) : SourceArgs (Fin 3) :=
  (passiveOriginalPoint a.1,a.2)

def JointControlGate (p : ChartParameters) (g : TX StageSpace→CKForcing) (N : TX StageSpace→Tangent)
    (a : JointArgs (Fin 3)) : Prop :=
    physicalTemporalGate p (temporalArgsLower a) (N (passiveOriginalPoint a.1)) ∧
    AnalyticTangent N (passiveOriginalPoint a.1) ∧
    AnalyticAt ℝ (flatRhs (actualTemporalCkRhs p g N)) (physicalTemporalPoint a)

private theorem analytic_passiveOriginalPoint (q : TX JointTransverse) :
    AnalyticAt ℝ (passiveOriginalPoint : TX JointTransverse→TX StageSpace) q :=
  analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)

theorem original_actual_control_patch_at_measured_circle
    (p : ChartParameters) (g : TX StageSpace→CKForcing) (N : TX StageSpace→Tangent)
    (X₀ V₀ : StageSpace→MovingInput) (y : ℝ)
    (AX : AnalyticAt ℝ X₀ (angularCenter tOriginalOrder y))
    (AV : AnalyticAt ℝ V₀ (angularCenter tOriginalOrder y))
    (H : TemporalMeasuredInitial p g N X₀ V₀ y) :
    let C:=nativeParameterChart tOriginalOrder
    let u:=passiveDir (K:=PreparationParameters) temporalStages
    let F:=passiveRhs (actualTemporalControlParameterRhs p g N)
    let B : Set (ExtState JointTransverse MovingInput (Fin 3)) :=
      interior {s|JointControlGate p g N (readArgs u s)}
    ∃ A : Patch (fun f q=>JointGood C u F (X₀∘Prod.fst) (V₀∘Prod.fst) f q ∧
      ParameterCircle.nativeStateGate C u B f q), A.y=y := by
  intro C u F B
  let a:=readArgs u (ParameterCircle.initialState u (X₀∘Prod.fst) (V₀∘Prod.fst) (temporalCompactAngle y))
  let b:=tInitialArgs X₀ V₀ y
  have E : temporalArgsLower a=temporalArgsLower b :=
    original_joint_temporal_control_initial_lower X₀ V₀ _ 0 AX AV
  have E0 : physicalTemporalPoint a=b := by
    refine Prod.ext (by rfl) ?_
    exact congrArg (fun j : LowerCKJet=>(j.point,j.sRate,j.spatialRate,j.spatialSecond,j.mixedSecond)) E
  obtain ⟨hn,hg,hf,hfd,hm,hmd,hd,hdd,hr⟩:=H
  let i : TX StageSpace→SourceArgs (Fin 3):=fun q=>(q,b.2)
  have IA : AnalyticAt ℝ i (passiveOriginalPoint a.1) := analyticAt_id.prod analyticAt_const
  have N0 : AnalyticTangent N (passiveOriginalPoint a.1) :=
    ⟨fun l=>AnalyticAt.comp (f:=i) (hn.1 l) IA,AnalyticAt.comp (f:=i) hn.2 IA⟩
  have G0 : AnalyticCKForcingAt g (passiveOriginalPoint a.1) :=
    ⟨AnalyticAt.comp (f:=i) hg.gss IA,fun l=>AnalyticAt.comp (f:=i) (hg.a l) IA,
      fun l j=>AnalyticAt.comp (f:=i) (hg.da l j) IA,
      fun l j=>AnalyticAt.comp (f:=i) (hg.dss l j) IA,
      AnalyticAt.comp (f:=i) hg.p IA,AnalyticAt.comp (f:=i) hg.py IA,
      AnalyticAt.comp (f:=i) hg.normal IA⟩
  let s : JointArgs (Fin 3)→TX StageSpace := fun q=>passiveOriginalPoint q.1
  have P : AnalyticAt ℝ s a :=
    (analytic_passiveOriginalPoint a.1).comp analyticAt_fst
  have gA : AnalyticCKForcingAt (fun q : JointArgs (Fin 3)=>g (passiveOriginalPoint q.1)) a :=
    ⟨AnalyticAt.comp (f:=s) G0.gss P,fun l=>AnalyticAt.comp (f:=s) (G0.a l) P,
      fun l j=>AnalyticAt.comp (f:=s) (G0.da l j) P,
      fun l j=>AnalyticAt.comp (f:=s) (G0.dss l j) P,
      AnalyticAt.comp (f:=s) G0.p P,AnalyticAt.comp (f:=s) G0.py P,
      AnalyticAt.comp (f:=s) G0.normal P⟩
  have nA : AnalyticTangent (fun q : JointArgs (Fin 3)=>N (passiveOriginalPoint q.1)) a :=
    ⟨fun l=>AnalyticAt.comp (f:=s) (N0.1 l) P,AnalyticAt.comp (f:=s) N0.2 P⟩
  have tA : AnalyticAt ℝ (fun q : JointArgs (Fin 3)=>q.1.1) a := analyticAt_fst.comp analyticAt_fst
  have cA : AnalyticAt ℝ (fun q : JointArgs (Fin 3)=> readTemporalControls q.1.2.2) a :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)))
  have gτ := original_temporal_quadratic_forcing_analytic gA tA cA
  have J := actual_temporal_parameter_lower_jet_analytic a
  have B0 : AnalyticAt ℝ (flatRhs (actualTemporalCkRhs p g N)) b :=
    original_CK_actual_temporal_solved_joint_analytic p (actual_temporal_argument_lower_jet_is_analytic b)
      hg hn hf hm hd hr
  rw [←E] at hf hfd hm hmd hd hdd hr
  have R : AnalyticAt ℝ (flatRhs F) a :=
    original_CK_actual_temporal_solved_joint_analytic p J gτ nA hf hm hd hr
  have M : ∀ᶠ w in 𝓝 a,physicalTemporalGate p (temporalArgsLower w) (N (passiveOriginalPoint w.1)) :=
    (physical_registered_stage_admissibility_is_a_neighborhood p J nA hf hfd hm hmd hd hdd hr).mono
      (fun w h=>⟨h.1,h.2.1 (temporalArgsLower w).sRate,h.2.2⟩)
  have BN : ∀ᶠ q in 𝓝 (passiveOriginalPoint a.1),AnalyticTangent N q := by
    have J : ∀ᶠ q in 𝓝 (passiveOriginalPoint a.1),∀ i,AnalyticAt ℝ (fun w=>(N w).1 i) q :=
      Filter.eventually_all.mpr fun i=>(N0.1 i).eventually_analyticAt
    exact (J.and N0.2.eventually_analyticAt).mono fun _ h=>⟨h.1,h.2⟩
  have bp : AnalyticAt ℝ physicalTemporalPoint a := P.prod analyticAt_snd
  have bt : Tendsto physicalTemporalPoint (𝓝 a) (𝓝 b) := by
    rw [←E0]
    exact bp.continuousAt.tendsto
  have BG : ∀ᶠ q in 𝓝 a,JointControlGate p g N q :=
    M.and ((P.continuousAt.tendsto.eventually BN).and
      (bt.eventually B0.eventually_analyticAt))
  have AB : ParameterCircle.initialState u (X₀∘Prod.fst) (V₀∘Prod.fst) (temporalCompactAngle y)∈B :=
    mem_interior_iff_mem_nhds.mpr ((rhs_arguments_analytic u _).continuousAt.tendsto.eventually BG)
  exact native_patch_from_joint_initial_germ C (parameter_chart_keeps_initial_circle _) u F _ _ y B
    isOpen_interior (AnalyticAt.comp (f:=(Prod.fst : JointTransverse→StageSpace)) AX analyticAt_fst)
      (AnalyticAt.comp (f:=(Prod.fst : JointTransverse→StageSpace)) AV analyticAt_fst) R AB

theorem original_actual_temporal_controls_glue_on_open_ring
    (p : ChartParameters) (g : TX StageSpace→CKForcing) (N : TX StageSpace→Tangent)
    (X₀ V₀ : StageSpace→MovingInput)
    (H : ∀ y∈temporalCompactRing, AnalyticAt ℝ X₀ (angularCenter tOriginalOrder y) ∧
      AnalyticAt ℝ V₀ (angularCenter tOriginalOrder y) ∧ TemporalMeasuredInitial p g N X₀ V₀ y) :
    ∃ U : Set (TX JointTransverse), IsOpen U ∧
      (∀ y∈temporalCompactRing,((0:ℝ),temporalCompactAngle y)∈U) ∧
      ∃ X : TX JointTransverse→MovingInput,
      ∀ q∈U,AnalyticAt ℝ X q ∧
        CKSecondOrderAt (passiveDir temporalStages) (passiveRhs (actualTemporalControlParameterRhs p g N)) X q ∧
        JointControlGate p g N (readArgs (passiveDir temporalStages) (state (physExt (passiveDir temporalStages) X) q)) ∧
        (q.1=0→X q=X₀ q.2.1 ∧ readPartial X evolutionAxis q=V₀ q.2.1) := by
  let C:=nativeParameterChart tOriginalOrder
  let u:=passiveDir (K:=PreparationParameters) temporalStages
  let F:=passiveRhs (actualTemporalControlParameterRhs p g N)
  let B : Set (ExtState JointTransverse MovingInput (Fin 3)) :=
    interior {s|JointControlGate p g N (readArgs u s)}
  let a := X₀∘(Prod.fst : JointTransverse→StageSpace)
  let b := V₀∘(Prod.fst : JointTransverse→StageSpace)
  let G f q := JointGood C u F a b f q ∧ ParameterCircle.nativeStateGate C u B f q
  have uniq : GermUnique G := by
    intro y f g hf hg hfg
    exact joint_glue_unique C (parameter_chart_keeps_initial_circle _) u F a b y f g hf hg
      (hfg.mono fun _ h=>⟨h.1.1,h.2.1⟩)
  have loc : GermLocal G := fun f g q e h=>
    ⟨joint_glue_local C u F a b f g q e h.1,native_state_gate_is_local C u B f g q e h.2⟩
  let U := C.symm ⁻¹' patchUnion G
  have OU : IsOpen U := (isOpen_iUnion fun A : Patch G=>isOpen_ball.prod isOpen_ball).preimage C.symm.continuous
  have CU (y : ℝ) (h : y∈temporalCompactRing) : ((0:ℝ),temporalCompactAngle y)∈U := by
    have c : C (0,y)=((0:ℝ),temporalCompactAngle y) := rfl
    obtain ⟨Ax,Av,Ms⟩:=H y h
    obtain ⟨A,Hy⟩ := original_actual_control_patch_at_measured_circle p g N X₀ V₀ y Ax Av Ms
    have z : (0,y)∈ patchUnion G :=
      mem_iUnion.mpr ⟨A,mem_ball_self A.hr,Hy ▸ mem_ball_self A.hr⟩
    change C.symm ((0:ℝ),temporalCompactAngle y)∈patchUnion G
    rwa [←c,C.symm_apply_apply]
  let X := glued G ∘ C.symm
  refine ⟨U,OU,CU,X,?_⟩
  intro q hq
  obtain ⟨AX,S,E⟩:=glued_is_good uniq loc (C.symm q) hq
  unfold JointGood at S
  unfold ParameterCircle.nativeStateGate at E
  simp only [C.apply_symm_apply] at S E
  exact ⟨AX.comp (C.symm.analyticAt q),S.1,interior_subset E,S.2.2⟩

#print axioms original_actual_control_patch_at_measured_circle
#print axioms original_actual_temporal_controls_glue_on_open_ring
end
end SAQG.Sections.Gravity.MaterialExterior
