import CK.ActualTemporalFourthJet
import CK.ActualTemporalOpenExistence
import Gravity.MaterialCKActualParameterAnalytic

/-! The real quadratic forcing is an analytic passive-parameter family
of the actual native temporal equations. Its lower geometry is always
read in the three physical directions, not in the control directions. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open Set Filter Matrix
open scoped Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 2400000

def readTemporalControls (k : PreparationParameters) : ℝ×ℝ := k.2.2
def writeTemporalControls (τ : ℝ×ℝ) : PreparationParameters := (0,0,τ)

def actualTemporalControlParameterRhs (p : ChartParameters)
    (g : TX StageSpace→CKForcing) (N : TX StageSpace→Tangent) : ParameterStageRhs (Fin 3) :=
  temporalParameterRhs p (fun k=>temporalQuadraticForcing g (readTemporalControls k)) (fun _=>N)

theorem original_temporal_quadratic_forcing_analytic
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {a : D}
    {g : D→CKForcing} {t : D→ℝ} {τ : D→ℝ×ℝ}
    (G : AnalyticCKForcingAt g a) (T : AnalyticAt ℝ t a) (C : AnalyticAt ℝ τ a) :
    AnalyticCKForcingAt (fun q=>actualTemporalAddControls (g q) (t q^2/2) (τ q)) a := by
  have A : AnalyticAt ℝ (fun q=>t q^2/2) a := (T.pow 2).div_const
  have a₁ : AnalyticAt ℝ (fun q=>(τ q).1) a := analyticAt_fst.comp C
  have a₂ : AnalyticAt ℝ (fun q=>(τ q).2) a := analyticAt_snd.comp C
  exact ⟨G.gss,G.a,G.da,G.dss,G.p.add (A.mul a₁),G.py,G.normal.add (A.mul a₂)⟩

theorem temporal_physical_arguments_on_passive_fibre
    (X : TX JointTransverse→MovingInput) (k : PreparationParameters) (q : TX StageSpace)
    (A : AnalyticAt ℝ X (fixedParameter k q)) :
    actualTemporalHistoryLower (parameterFibre X k) q =
      temporalArgsLower (readArgs (passiveDir temporalStages)
        (state (physExt (passiveDir temporalStages) X) (fixedParameter k q))) := by
  let u:=temporalStages
  let w:=passiveDir (K:=PreparationParameters) u
  let P:=parameterFibre X k
  let XP:=physExt w X
  have E : physExt u P =ᶠ[𝓝 q] parameterFibre XP k := by
    filter_upwards [(fixed_parameter_analytic k q).continuousAt.tendsto.eventually A.eventually_analyticAt]
      with z h
    unfold physExt
    exact Prod.ext rfl (Prod.ext (parameter_fibre_partial k evolutionAxis h.differentiableAt)
      (funext fun i=>parameter_fibre_partial k (transverseAxis (u i)) h.differentiableAt))
  have B : AnalyticAt ℝ XP (fixedParameter k q) := physical_enlarged_analytic w A
  have C (i : Fin 3) : spaceDeriv (physExt temporalStages (parameterFibre X k)) q (temporalStages i) =
      spaceDeriv (physExt (passiveDir temporalStages) X) (fixedParameter k q) (passiveDir temporalStages i) := by
    unfold spaceDeriv
    rw [E.fderiv_eq]
    exact parameter_fibre_partial k (transverseAxis (u i)) B.differentiableAt
  unfold actualTemporalHistoryLower actualTemporalStateLower temporalArgsLower readArgs state
  dsimp only
  rw [E.eq_of_nhds]
  simp only [C]
  rfl

private theorem temporal_control_initial_args_values (a b : StageSpace→MovingInput)
    (x : StageSpace) (k : PreparationParameters)
    (A : AnalyticAt ℝ a x) (B : AnalyticAt ℝ b x) :
    temporalArgsLower (readArgs (passiveDir temporalStages) (ParameterCircle.initialState (passiveDir temporalStages)
      (a ∘ Prod.fst : JointTransverse→MovingInput) (b ∘ Prod.fst) (x,k))) =
    temporalArgsLower (readArgs temporalStages (initialStageState temporalStages a b x)) := by
  let u:=temporalStages
  let J:=materialInitialExt u a b
  let Jp:=materialInitialExt (passiveDir (K:=PreparationParameters) u) (a ∘ Prod.fst) (b ∘ Prod.fst)
  let L : JointTransverse→L[ℝ]StageSpace:=ContinuousLinearMap.fst ℝ StageSpace PreparationParameters
  have A' (z : StageSpace) (h : AnalyticAt ℝ a z) :
      AnalyticAt ℝ (fun x=>fun i=>fderiv ℝ a x (u i)) z := by
    apply AnalyticAt.pi
    intro i
    exact ((ContinuousLinearMap.apply ℝ MovingInput (u i)).analyticAt _).comp h.fderiv
  have JA : AnalyticAt ℝ J x := A.prod (B.prod (A' x A))
  have JE : Jp =ᶠ[𝓝 (x,k)] J ∘ L := by
    have T : Tendsto L (𝓝 (x,k)) (𝓝 x) := L.continuous.continuousAt.tendsto
    filter_upwards [T.eventually A.eventually_analyticAt] with z h
    unfold Jp J materialInitialExt
    change (a (L z),b (L z),fun i=>fderiv ℝ (a ∘ L) z (passiveDir u i)) =
      (a (L z),b (L z),fun i=>fderiv ℝ a (L z) (u i))
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    change fderiv ℝ (a ∘ L) z (u i,0) = fderiv ℝ a (L z) (u i)
    rw [(h.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv]
    rfl
  have DF : fderiv ℝ Jp (x,k) = (fderiv ℝ J x).comp L :=
    JE.fderiv_eq.trans (JA.differentiableAt.hasFDerivAt.comp (x,k) L.hasFDerivAt).fderiv
  have Xeq : Jp (x,k)=J x := JE.eq_of_nhds
  change temporalArgsLower (readArgs (passiveDir u) ((0,x,k),Jp (x,k),fderiv ℝ Jp (x,k)))=
    temporalArgsLower (readArgs u ((0,x),J x,fderiv ℝ J x))
  rw [DF,Xeq]
  rfl

theorem original_joint_temporal_control_initial_lower
    (a b : StageSpace→MovingInput) (x : StageSpace) (k : PreparationParameters)
    (A : AnalyticAt ℝ a x) (B : AnalyticAt ℝ b x) :
    temporalArgsLower (readArgs (passiveDir temporalStages) (ParameterCircle.initialState (passiveDir temporalStages)
      (a ∘ Prod.fst : JointTransverse→MovingInput) (b ∘ Prod.fst) (x,k))) =
    temporalArgsLower (readArgs temporalStages (initialStageState temporalStages a b x)) :=
  temporal_control_initial_args_values a b x k A B

#print axioms original_temporal_quadratic_forcing_analytic
#print axioms temporal_physical_arguments_on_passive_fibre
#print axioms original_joint_temporal_control_initial_lower
end
end SAQG.Sections.Gravity.MaterialExterior
