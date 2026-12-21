import AxialJoined
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1500000
set_option autoImplicit false

open ParameterCircle Metric SAQG.Quantum.CompactReference
set_option synthInstance.maxSize 1024
variable {I : Type} [Fintype I] {σ : Equiv.Perm (Fin 3)} {u : I→StageSpace}
  {F : ParameterStageRhs I} {a b : JointTransverse→MovingInput}
  {f : JointLift→MovingInput} {r : ℝ}
abbrev axis (σ : Equiv.Perm (Fin 3)) (k : PreparationParameters) (y : ℝ) : JointTransverse :=
  (angularCenter σ y,k)

structure StageInput (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace) (F : ParameterStageRhs I)
    (a b : JointTransverse→MovingInput) where
  B : Set (ExtState JointTransverse MovingInput I)
  hB : IsOpen B
  Ha : ∀ y : ℝ, AnalyticAt ℝ a (angularCenter σ y, 0)
  Hb : ∀ y : ℝ, AnalyticAt ℝ b (angularCenter σ y, 0)
  HE : ∀ y : ℝ, AnalyticAt ℝ (flatRhs (passiveRhs F))
      (readArgs (passiveDir u) (initialState (passiveDir u) a b (angularCenter σ y,0)))
  HM : ∀ y : ℝ, initialState (passiveDir u) a b (angularCenter σ y,0) ∈ B
  HF : ∀ f q, NativeParameterGood σ u F a b B f q →
      NativeParameterGood σ u F a b B (registeredDeck ∘ f ∘ ParameterCircle.deckBack)
        (ParameterCircle.deck q)
  HR : ∀ f q, NativeParameterGood σ u F a b B f q →
      NativeParameterGood σ u F a b B (registeredDeckInverse ∘ f ∘ ParameterCircle.deck)
        (ParameterCircle.deckBack q)

def OnStage (D : StageInput σ u F a b) (r : ℝ) (f : JointLift→MovingInput) : Prop :=
  0<r ∧ ∀ q : JointLift, ‖q.1‖<r →
    AnalyticAt ℝ f q ∧ NativeParameterGood σ u F a b D.B f q ∧
    f (ParameterCircle.deck q) = registeredDeck (f q)

theorem StageInput.solve (D : StageInput σ u F a b) (p : ChartParameters) :
    ∃ r f, OnStage D r f := by
  obtain ⟨s,hs,Y,hY⟩ := actual_joint_registered_parameter_solution p σ u F a b D.B D.hB D.Ha D.Hb D.HE D.HM D.HF D.HR
  refine ⟨s,Y,hs,?_⟩
  intro q hq
  have h := hY q ⟨mem_ball_zero_iff.mpr hq,mem_univ _⟩
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem OnStage.slice {D : StageInput σ u F a b} (h : OnStage D r f)
    (k : PreparationParameters) (hk : ‖k‖<r) (y : ℝ) :
    AnalyticAt ℝ f (incomingParameterSlice σ (axis σ k y)) ∧
    AnalyticAt ℝ (priorNativeOnStage σ f) (0,axis σ k y) ∧
    (∀ᶠ x in 𝓝 (axis σ k y), priorNativeOnStage σ f (0,x)=a x ∧
      readPartial (priorNativeOnStage σ f) evolutionAxis (0,x)=b x) := by
  let C := nativeParameterChart σ
  have ctr : C ((0,k),y)=(0,axis σ k y) := rfl
  have eq : incomingParameterSlice σ (axis σ k y)=((0,k),y) :=
    C.symm_apply_eq.mpr ctr.symm
  have m : ‖(incomingParameterSlice σ (axis σ k y)).1‖<r := by
    rw [eq,Prod.norm_def]
    exact max_lt (by simpa using h.1) hk
  have af := (h.2 _ m).1
  change AnalyticAt ℝ f (C.symm (0,axis σ k y)) at af
  refine ⟨af, af.comp (C.symm.analyticAt (0,axis σ k y)),?_⟩
  have c := (continuous_fst.comp (incomingParameterSlice σ).continuous).norm
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds m)] with x hx
  have G := (h.2 (incomingParameterSlice σ x) hx).2.1.1
  have g := G.2.2
  generalize hxq : nativeParameterChart σ (incomingParameterSlice σ x) = q at g
  have e : q=(0,x) := hxq.symm.trans (C.apply_symm_apply _)
  subst q
  rw [show nativeParameterChart σ (incomingParameterSlice σ x) = (0,x) from C.apply_symm_apply _] at g
  exact g rfl
#print axioms StageInput.solve
#print axioms OnStage.slice
end
end SAQG.Sections.Gravity.MaterialExterior
