import CK.QuietFrozenReference
/-! The preceding x solve depends on δ only when the chosen early rows and data do. Free temporal ε and τ do not change the quiet baseline at δ=0. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.QuietAnalyticChart
open Filter Set Metric
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 1024
variable {I : Type*} [Fintype I]

theorem actual_nearby_parameter_germ_records
    (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace) (F : ParameterStageRhs I)
    (a b : JointTransverse→MovingInput) (B : Set (ExtState JointTransverse MovingInput I))
    (f : JointLift→MovingInput) (y : ℝ) (ρ : ℝ) (k : PreparationParameters)
    (Pρ : ((0:Lateral),k)∈ball (0:Lateral×PreparationParameters) ρ)
    (H : ∀ q∈ball (0:Lateral×PreparationParameters) ρ×ˢ(univ:Set ℝ),
      AnalyticAt ℝ f q ∧ NativeParameterGood σ u F a b B f q) :
    let X:=nativeFrozenStage σ f k
    let x:=angularCenter σ y
    AnalyticAt ℝ X (0,x) ∧
      (∀ᶠ q in 𝓝 ((0:ℝ),x),CKSecondOrderAt u (F k) X q) ∧
      ((fun q=>X (0,q))=ᶠ[𝓝 x] fun q=>a (q,k)) ∧
      (fun q=>readPartial X evolutionAxis (0,q))=ᶠ[𝓝 x] fun q=>b (q,k) := by
  intro X x
  let C:=nativeStageChart σ
  have D : C ((0:Lateral),y)=(0,x) := Prod.ext (stages_keep_initial_circle σ y) rfl
  have E : C.symm (0,x)=((0:Lateral),y) := by rw [←D,C.symm_apply_apply]
  let J : LiftedTube→JointLift:=fun q=>((q.1,k),q.2)
  have JC : Continuous J := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have K : Tendsto (J ∘ C.symm) (𝓝 ((0:ℝ),x)) (𝓝 (((0:Lateral),k),y)) := by
    have K₀ := (JC.comp C.symm.continuous).continuousAt (x:=((0:ℝ),x)) |>.tendsto
    have J0 : J ((0:Lateral),y)=(((0:Lateral),k),y):=rfl
    simpa only [Function.comp_apply,E,J0] using K₀
  have O : IsOpen (ball (0:Lateral×PreparationParameters) ρ×ˢ(univ:Set ℝ)) := isOpen_ball.prod isOpen_univ
  have Q : ∀ᶠ q : TX StageSpace in 𝓝 ((0:ℝ),x),
      AnalyticAt ℝ X q ∧ CKSecondOrderAt u (F k) X q ∧
        (q.1=0→X q=a (q.2,k) ∧ readPartial X evolutionAxis q=b (q.2,k)) := by
    have M : ∀ᶠ w : JointLift in 𝓝 (((0:Lateral),k),y),
      w∈ball (0:Lateral×PreparationParameters) ρ×ˢ(univ:Set ℝ) :=
      O.mem_nhds ⟨Pρ,trivial⟩
    filter_upwards [K.eventually M] with q m
    have O := H _ m
    have t := actual_parameter_stage_physical_equation_and_trace σ u F a b B f k (C.symm q) O.1 O.2
    simpa only [X,nativeFrozenStage,C,ContinuousLinearEquiv.apply_symm_apply] using t
  let e : StageSpace→L[ℝ]TX StageSpace:=ContinuousLinearMap.inr ℝ ℝ StageSpace
  have QT : ∀ᶠ q : StageSpace in 𝓝 x, X (0,q)=a (q,k) ∧ readPartial X evolutionAxis (0,q)=b (q,k) :=
    (e.continuous.continuousAt.tendsto.eventually Q).mono fun _ h=>h.2.2 rfl
  exact ⟨Q.self_of_nhds.1,Q.mono (fun _ h=>h.2.1),QT.mono (fun _ h=>h.1),QT.mono (fun _ h=>h.2)⟩

theorem original_x_stage_quiet_at_every_delta_zero_preparation
    (p : ChartParameters) (N : TX StageSpace→Tangent)
    (hκ : 0<p.κ) (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hd : 0<p.d) (hn : p.d^2=3*p.κ/2)
    (F : ParameterStageRhs (Fin 2)) (a b : JointTransverse→MovingInput)
    (B : Set (ExtState JointTransverse MovingInput (Fin 2))) (f : JointLift→MovingInput)
    (y ρ : ℝ) (k : PreparationParameters)
    (Pρ : ((0:Lateral),k)∈ball (0:Lateral×PreparationParameters) ρ)
    (H : ∀ q∈ball (0:Lateral×PreparationParameters) ρ×ˢ(univ:Set ℝ),
      AnalyticAt ℝ f q ∧ NativeParameterGood xOriginalOrder radialStages F a b B f q)
    (E : F k=originalXStageFirstRhs p xReferenceR (xReferenceG p) N (xReferenceFree p N))
    (Da : ∀ q,a (q,k)=quietXProfile (0,q))
    (Db : ∀ q,b (q,k)=readPartial quietXProfile evolutionAxis (0,q))
    (A : let x:=angularCenter xOriginalOrder y; let X:=nativeFrozenStage xOriginalOrder f k
      AnalyticAt ℝ (flatRhs (F k)) (readArgs radialStages (state (physExt radialStages X) (0,x))))
    (R : ∀ᶠ q in 𝓝 ((0:ℝ),angularCenter xOriginalOrder y),QuietEarlyRegular p (quietXProfile q).1 (N q)) :
    nativeFrozenStage xOriginalOrder f k=ᶠ[𝓝 ((0:ℝ),angularCenter xOriginalOrder y)]quietXProfile := by
  obtain ⟨aX,eq,ic,vc⟩:=actual_nearby_parameter_germ_records xOriginalOrder radialStages F a b B f y ρ k Pρ H
  rw [E] at A eq
  exact actual_delta_zero_x_CK_has_literal_quiet_jets p N hκ ha hab hd hn _ _ aX A R eq
    (ic.mono fun q h=>h.trans (Da q)) (vc.mono fun q h=>h.trans (Db q))

#print axioms actual_nearby_parameter_germ_records
#print axioms original_x_stage_quiet_at_every_delta_zero_preparation
end
end SAQG.Sections.Gravity.MaterialExterior
