import CK.QuietStageUniqueness
import Gravity.MaterialCKActualParameterStages
/-! The genuine passive-parameter CK solution at zero preparation
restricts to the regular literal quiet spatial branch. This is an
equality of analytic solution germs, hence also of native measured
covariant second forms; no moving-δ acceleration equality is assumed. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.QuietAnalyticChart
open Filter Set Metric
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 1024
variable {I : Type*} [Fintype I]

def nativeFrozenStage (σ : Equiv.Perm (Fin 3)) (f : JointLift→MovingInput) (k : PreparationParameters) :
    TX StageSpace→MovingInput :=
  freezeNativeHistory f k ∘ (nativeStageChart σ).symm

theorem actual_zero_parameter_germ_records
    (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace) (F : ParameterStageRhs I)
    (a b : JointTransverse→MovingInput) (B : Set (ExtState JointTransverse MovingInput I))
    (f : JointLift→MovingInput) (y : ℝ) (ρ : ℝ) (Pρ : 0<ρ)
    (H : ∀ q∈ball (0:Lateral×PreparationParameters) ρ×ˢ(univ:Set ℝ),
      AnalyticAt ℝ f q ∧ NativeParameterGood σ u F a b B f q) :
    let X:=nativeFrozenStage σ f 0
    let x:=angularCenter σ y
    AnalyticAt ℝ X (0,x) ∧
      (∀ᶠ q in 𝓝 ((0:ℝ),x),CKSecondOrderAt u (F 0) X q) ∧
      ((fun q=>X (0,q))=ᶠ[𝓝 x] fun q=>a (q,0)) ∧
      (fun q=>readPartial X evolutionAxis (0,q))=ᶠ[𝓝 x] fun q=>b (q,0) := by
  intro X x
  let C:=nativeStageChart σ
  have D : C ((0:Lateral),y)=(0,x) := Prod.ext (stages_keep_initial_circle σ y) rfl
  have E : C.symm (0,x)=((0:Lateral),y) := by rw [←D,C.symm_apply_apply]
  let J : LiftedTube→JointLift:=fun q=>((q.1,0),q.2)
  have JC : Continuous J := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have K : Tendsto (J ∘ C.symm) (𝓝 ((0:ℝ),x)) (𝓝 ((0:Lateral×PreparationParameters),y)) := by
    have K₀ := (JC.comp C.symm.continuous).continuousAt (x:=((0:ℝ),x)) |>.tendsto
    have J0 : J ((0:Lateral),y)=((0:Lateral×PreparationParameters),y):=rfl
    simpa only [Function.comp_apply,E,J0] using K₀
  have O : IsOpen (ball (0:Lateral×PreparationParameters) ρ×ˢ(univ:Set ℝ)) := isOpen_ball.prod isOpen_univ
  have Q : ∀ᶠ q : TX StageSpace in 𝓝 ((0:ℝ),x),
      AnalyticAt ℝ X q ∧ CKSecondOrderAt u (F 0) X q ∧
        (q.1=0→X q=a (q.2,0) ∧ readPartial X evolutionAxis q=b (q.2,0)) := by
    have M : ∀ᶠ w : JointLift in 𝓝 ((0:Lateral×PreparationParameters),y),
      w∈ball (0:Lateral×PreparationParameters) ρ×ˢ(univ:Set ℝ) :=
      O.mem_nhds ⟨mem_ball_self Pρ,trivial⟩
    filter_upwards [K.eventually M] with q m
    have O := H _ m
    have t := actual_parameter_stage_physical_equation_and_trace σ u F a b B f 0 (C.symm q) O.1 O.2
    simpa only [X,nativeFrozenStage,C,ContinuousLinearEquiv.apply_symm_apply] using t
  let e : StageSpace→L[ℝ]TX StageSpace:=ContinuousLinearMap.inr ℝ ℝ StageSpace
  have QT : ∀ᶠ q : StageSpace in 𝓝 x, X (0,q)=a (q,0) ∧ readPartial X evolutionAxis (0,q)=b (q,0) :=
    (e.continuous.continuousAt.tendsto.eventually Q).mono fun _ h=>h.2.2 rfl
  exact ⟨Q.self_of_nhds.1,Q.mono (fun _ h=>h.2.1),QT.mono (fun _ h=>h.1),QT.mono (fun _ h=>h.2)⟩

def historyCovariantSecond (p : ChartParameters) (X : TX StageSpace→MovingInput)
    (d e : TX StageSpace) (q : TX StageSpace) : Tangent :=
  actualChartLowerSecond p (X q) (readPartial X d q) (readPartial X e q) (readPartial (readPartial X e) d q)

theorem history_covariant_second_respects_germs (p : ChartParameters) {q : TX StageSpace}
    {X Y : TX StageSpace→MovingInput} (H : X=ᶠ[𝓝 q]Y) (d e : TX StageSpace) :
    historyCovariantSecond p X d e=ᶠ[𝓝 q]historyCovariantSecond p Y d e := by
  have D (a : TX StageSpace) : readPartial X a=ᶠ[𝓝 q]readPartial Y a :=
    (H.fderiv (𝕜:=ℝ)).mono fun _ h=>congrArg (fun L : TX StageSpace→L[ℝ]MovingInput=>L a) h
  have Q : readPartial (readPartial X e) d=ᶠ[𝓝 q]readPartial (readPartial Y e) d :=
    ((D e).fderiv (𝕜:=ℝ)).mono fun _ h=>congrArg (fun L : TX StageSpace→L[ℝ]MovingInput=>L d) h
  filter_upwards [H,D d,D e,Q] with z a b c d
  simp only [historyCovariantSecond,a,b,c,d]

theorem actual_frozen_z_parameter_baseline_quiet
    (p : ChartParameters) (N : TX StageSpace→Tangent)
    (hκ : 0<p.κ) (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hd : 0<p.d) (hn : p.d^2=3*p.κ/2)
    (F : ParameterStageRhs Unit) (a b : JointTransverse→MovingInput)
    (B : Set (ExtState JointTransverse MovingInput Unit)) (f : JointLift→MovingInput)
    (y ρ : ℝ) (Pρ : 0<ρ)
    (H : ∀ q∈ball (0:Lateral×PreparationParameters) ρ×ˢ(univ:Set ℝ),
      AnalyticAt ℝ f q ∧ NativeParameterGood zOriginalOrder (fun _ : Unit=>yStage) F a b B f q)
    (E : F 0=originalZStageFirstRhs p zReferenceR (zReferenceG p) N (zReferenceFree p N))
    (Da : ∀ q,a (q,0)=quietZProfile (0,q))
    (Db : ∀ q,b (q,0)=readPartial quietZProfile evolutionAxis (0,q))
    (A : let x:=angularCenter zOriginalOrder y; let X:=nativeFrozenStage zOriginalOrder f 0
      AnalyticAt ℝ (flatRhs (F 0)) (readArgs (fun _ : Unit=>yStage) (state (physExt (fun _ : Unit=>yStage) X) (0,x))))
    (R : ∀ᶠ q in 𝓝 ((0:ℝ),angularCenter zOriginalOrder y),QuietEarlyRegular p (quietZProfile q).1 (N q)) :
    nativeFrozenStage zOriginalOrder f 0=ᶠ[𝓝 ((0:ℝ),angularCenter zOriginalOrder y)]quietZProfile := by
  obtain ⟨aX,eq,ic,vc⟩:=actual_zero_parameter_germ_records zOriginalOrder (fun _ : Unit=>yStage) F a b B f y ρ Pρ H
  rw [E] at A eq
  exact actual_delta_zero_z_CK_has_literal_quiet_jets p N hκ ha hab hd hn _ _ aX A R eq
    (ic.mono fun q h=>h.trans (Da q)) (vc.mono fun q h=>h.trans (Db q))

theorem actual_frozen_x_parameter_baseline_quiet
    (p : ChartParameters) (N : TX StageSpace→Tangent)
    (hκ : 0<p.κ) (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hd : 0<p.d) (hn : p.d^2=3*p.κ/2)
    (F : ParameterStageRhs (Fin 2)) (a b : JointTransverse→MovingInput)
    (B : Set (ExtState JointTransverse MovingInput (Fin 2))) (f : JointLift→MovingInput)
    (y ρ : ℝ) (Pρ : 0<ρ)
    (H : ∀ q∈ball (0:Lateral×PreparationParameters) ρ×ˢ(univ:Set ℝ),
      AnalyticAt ℝ f q ∧ NativeParameterGood xOriginalOrder radialStages F a b B f q)
    (E : F 0=originalXStageFirstRhs p xReferenceR (xReferenceG p) N (xReferenceFree p N))
    (Da : ∀ q,a (q,0)=quietXProfile (0,q))
    (Db : ∀ q,b (q,0)=readPartial quietXProfile evolutionAxis (0,q))
    (A : let x:=angularCenter xOriginalOrder y; let X:=nativeFrozenStage xOriginalOrder f 0
      AnalyticAt ℝ (flatRhs (F 0)) (readArgs radialStages (state (physExt radialStages X) (0,x))))
    (R : ∀ᶠ q in 𝓝 ((0:ℝ),angularCenter xOriginalOrder y),QuietEarlyRegular p (quietXProfile q).1 (N q)) :
    nativeFrozenStage xOriginalOrder f 0=ᶠ[𝓝 ((0:ℝ),angularCenter xOriginalOrder y)]quietXProfile := by
  obtain ⟨aX,eq,ic,vc⟩:=actual_zero_parameter_germ_records xOriginalOrder radialStages F a b B f y ρ Pρ H
  rw [E] at A eq
  exact actual_delta_zero_x_CK_has_literal_quiet_jets p N hκ ha hab hd hn _ _ aX A R eq
    (ic.mono fun q h=>h.trans (Da q)) (vc.mono fun q h=>h.trans (Db q))

#print axioms actual_zero_parameter_germ_records
#print axioms history_covariant_second_respects_germs
#print axioms actual_frozen_z_parameter_baseline_quiet
#print axioms actual_frozen_x_parameter_baseline_quiet
end
end SAQG.Sections.Gravity.MaterialExterior
