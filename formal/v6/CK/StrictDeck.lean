import CK.DerivativeTransport
import Gravity.MaterialCKTemporalSolveDeck
/-! The registered return remains valid for a genuine admissible subfamily:
rank/decoder/mark and connection are separate from analyticity of the RHS. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Quantum.CompactReference
open Set Filter Metric
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 750000
variable {I : Type*} [Fintype I]

/-- All three original stages may refine nativeCKGood by any true
germ-local physical admissibility rows; the conclusion stays in that
refinement, rather than forgetting admissibility during gluing. -/
theorem original_stage_actual_admissible_return
    (p : ChartParameters) (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace)
    (F : CKLowerRhs StageSpace MovingInput I) (X₀ V₀ : StageSpace→MovingInput)
    (Adm : (LiftedTube→MovingInput)→LiftedTube→Prop)
    (L : MaterialGoodGermLocal Adm)
    (Cov : AnalyticDeckCovariance (fun f q=>nativeCKGood (nativeStageChart σ) u F X₀ V₀ f q ∧ Adm f q)
      registeredDeck registeredDeckInverse)
    (W : ∀ y : ℝ,∃ A : MaterialAnalyticCauchyPatch
       (fun f q=>nativeCKGood (nativeStageChart σ) u F X₀ V₀ f q ∧ Adm f q),A.y=y) :
    ∃ (ρ : ℝ) (f : LiftedTube→MovingInput),0<ρ ∧
      ∀ q∈ball (0:Lateral) ρ×ˢ(univ:Set ℝ),AnalyticAt ℝ f q ∧
        (nativeCKGood (nativeStageChart σ) u F X₀ V₀ f q ∧ Adm f q) ∧
        f (materialAngularDeck q)=registeredDeck (f q) ∧
        movingLaboratory p (f (materialAngularDeck q))=movingLaboratory p (f q) ∧
        movingU p (f (materialAngularDeck q))=movingU p (f q)*Ws := by
  let G:=nativeCKGood (nativeStageChart σ) u F X₀ V₀
  let GA:=fun f q=>G f q ∧ Adm f q
  have U : MaterialGermUnique GA := fun y f g hf hg H=>
    native_CK_glue_unique (nativeStageChart σ) (stages_keep_initial_circle σ) u F X₀ V₀ y f g hf hg
      (H.mono fun _ h=>⟨h.1.1,h.2.1⟩)
  have C : MaterialGoodGermLocal GA := fun f g q H h=>
    ⟨native_CK_glue_local (nativeStageChart σ) u F X₀ V₀ f g q H h.1,L f g q H h.2⟩
  obtain ⟨r,R,V⟩:=analytic_CK_uniform_full_circle Cov W
  refine ⟨r,gluedCauchy GA,R,?_⟩
  intro q Q;obtain ⟨A,B⟩:=original_CK_analytic_glue U C q (V Q)
  have D:=analytic_CK_glue_true_deck U Cov (V Q)
  have J:=literal_registered_field_right_return p (gluedCauchy GA q)
  exact ⟨A,B,D,D ▸ J.1,D ▸ J.2⟩

/-- Bind to actual temporal shifted solutions: no "PDE equivariance"
postulate. Physical row/connection admissibility and nonsingularity
are precisely the hypotheses of the native finite solve theorem. -/
theorem original_temporal_equation_deck_transport
    (p : ChartParameters) (u : Fin 3→StageSpace) (d : TX StageSpace)
    {X : TX StageSpace→MovingInput} {q : TX StageSpace} (U : AnalyticAt ℝ X q)
    (g : CKForcing) (N : Tangent)
    (h : DeckLowerAdmissibility p (actualTemporalLowerJet u X q))
    (hΓ : ActualConnectionDeckNeighborhood p
      ((actualTemporalLowerJet u X q).point,(actualTemporalLowerJet u X q).sRate))
    (H₀ : (analyticCKMatrix p (actualTemporalLowerJet u X q) N).det≠0)
    (H₁ : (analyticCKMatrix p (registeredCKLowerJet (actualTemporalLowerJet u X q))
        (physicalDeckTangent N)).det≠0)
    (E : readPartial (readPartial X evolutionAxis) evolutionAxis q=
        solvedOrdinaryCK p (actualTemporalLowerJet u X q) g N) :
    let Y:=affineTransport d angleIncrement X
    readPartial (readPartial Y evolutionAxis) evolutionAxis (q+d)=
      solvedOrdinaryCK p (actualTemporalLowerJet u Y (q+d)) g (physicalDeckTangent N) := by
  have A := affineTransport_second d angleIncrement U evolutionAxis evolutionAxis
  change readPartial (readPartial (affineTransport d angleIncrement X) evolutionAxis) evolutionAxis (q+d)=
    literalDeckRateCLM (readPartial (readPartial X evolutionAxis) evolutionAxis q) at A
  dsimp only
  rw [A,E,temporal_lower_jet_transports u d U]
  exact (original_actual_temporal_solved_ordinary_deck p _ g N h hΓ H₀ H₁).symm
/-- The exact temporal admissibility from the measured chart/source
deck theorems. No rank is inferred from the native analyticity gate. -/
def temporalNativeAdmissible (p : ChartParameters) (N : TX StageSpace→Tangent)
    (f : LiftedTube→MovingInput) (q : LiftedTube) : Prop :=
  let C:=nativeStageChart tOriginalOrder
  let j:=actualTemporalLowerJet temporalStages (f ∘ C.symm) (C q)
  DeckLowerAdmissibility p j ∧ ActualConnectionDeckNeighborhood p (j.point,j.sRate) ∧
    (analyticCKMatrix p j (N (C q))).det≠0 ∧
    (analyticCKMatrix p (registeredCKLowerJet j) (physicalDeckTangent (N (C q)))).det≠0

theorem temporal_native_admissibility_is_germ_local (p : ChartParameters) (N : TX StageSpace→Tangent) :
    MaterialGoodGermLocal (temporalNativeAdmissible p N) := by
  intro f g q H
  let C:=nativeStageChart tOriginalOrder
  let a:=C q
  let X:=f ∘ C.symm
  let Y:=g ∘ C.symm
  have T : Tendsto C.symm (𝓝 a) (𝓝 (C.symm a)) := C.symm.continuous.continuousAt.tendsto
  rw [show C.symm a=q from C.symm_apply_apply q] at T
  have M : X=ᶠ[𝓝 a]Y := T.eventually (show ∀ᶠ x in 𝓝 q,f x=g x from H)
  have M₁ (v : TX StageSpace) : readPartial X v =ᶠ[𝓝 a] readPartial Y v :=
    M.fderiv.mono (fun _ e=>congrArg (fun L : TX StageSpace→L[ℝ]MovingInput=>L v) e)
  have M₂ (v w : TX StageSpace) : readPartial (readPartial X v) w a=readPartial (readPartial Y v) w a :=
    congrArg (fun L : TX StageSpace→L[ℝ]MovingInput=>L w) (M₁ v).fderiv_eq
  have J : actualTemporalLowerJet temporalStages X a=actualTemporalLowerJet temporalStages Y a := by
    unfold actualTemporalLowerJet
    simp_rw [M.eq_of_nhds,fun v=>(M₁ v).eq_of_nhds,M₂]
  let G:=fun j : LowerCKJet=>DeckLowerAdmissibility p j ∧ ActualConnectionDeckNeighborhood p (j.point,j.sRate) ∧
      (analyticCKMatrix p j (N a)).det≠0 ∧
      (analyticCKMatrix p (registeredCKLowerJet j) (physicalDeckTangent (N a))).det≠0
  change G (actualTemporalLowerJet temporalStages X a)→G (actualTemporalLowerJet temporalStages Y a)
  rw [J];exact id

theorem original_temporal_admissible_registered_return (p : ChartParameters) (g : TX StageSpace→CKForcing)
    (N : TX StageSpace→Tangent) (X₀ V₀ : StageSpace→MovingInput)
    (Cov : AnalyticDeckCovariance (fun f q=>tNativeGood p g N X₀ V₀ f q ∧ temporalNativeAdmissible p N f q)
      registeredDeck registeredDeckInverse)
    (W : ∀ y : ℝ,∃ A : MaterialAnalyticCauchyPatch
       (fun f q=>tNativeGood p g N X₀ V₀ f q ∧ temporalNativeAdmissible p N f q),A.y=y) :
    ∃ (ρ : ℝ) (f : LiftedTube→MovingInput),0<ρ ∧
      ∀ q∈ball (0:Lateral) ρ×ˢ(univ:Set ℝ),AnalyticAt ℝ f q ∧
        (tNativeGood p g N X₀ V₀ f q ∧ temporalNativeAdmissible p N f q) ∧
        f (materialAngularDeck q)=registeredDeck (f q) ∧
        movingLaboratory p (f (materialAngularDeck q))=movingLaboratory p (f q) ∧
        movingU p (f (materialAngularDeck q))=movingU p (f q)*Ws :=
  original_stage_actual_admissible_return p tOriginalOrder temporalStages (actualTemporalCkRhs p g N) X₀ V₀
    (temporalNativeAdmissible p N) (temporal_native_admissibility_is_germ_local p N) Cov W
#print axioms temporal_native_admissibility_is_germ_local
#print axioms original_temporal_admissible_registered_return
#print axioms original_stage_actual_admissible_return
#print axioms original_temporal_equation_deck_transport
end
end SAQG.Sections.Gravity.MaterialExterior
