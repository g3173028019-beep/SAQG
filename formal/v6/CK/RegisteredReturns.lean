import CK.AffineGlue
import Gravity.MaterialCKRegisteredCircle
/-! Affine state transformation at the actual registered angular seam.
Any stage providing literal PDE/deck covariance uses the same connection
between uniqueness, gluing, and laboratory/compact returns. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Quantum.CompactReference
open Set Metric
open scoped Matrix Matrix.Norms.Operator Topology
noncomputable section
set_option maxHeartbeats 650000
def registeredDeckInverse (q : MovingInput) : MovingInput :=
  ((ct q,cx q,cz q,cy q-2*Real.pi),registeredDeckOffsets q.2)

theorem true_registered_state_deck_affine (q : MovingInput) :
    registeredDeck q=q+((0,0,0,2*Real.pi),0)+((0,0,0,0),registeredDeckOffsets q.2-q.2) := by
  apply Prod.ext
  · change (ct q,cx q,cz q,cy q+2*Real.pi)=_
    rcases q with ⟨⟨t,x,z,y⟩,v⟩;simp [ct,cx,cz,cy,Prod.add_def]
  · change registeredDeckOffsets q.2= q.2+0+(registeredDeckOffsets q.2-q.2)
    abel
private def deckLinear : MovingInput→L[ℝ]MovingInput :=
  (ContinuousLinearMap.inl ℝ Spacetime FieldOffsets).comp (ContinuousLinearMap.fst ℝ Spacetime FieldOffsets)+
    (ContinuousLinearMap.inr ℝ Spacetime FieldOffsets).comp
      (originalRegisteredOffsetTwist.comp (ContinuousLinearMap.snd ℝ Spacetime FieldOffsets))

theorem native_registered_deck_analytic (q : MovingInput) : AnalyticAt ℝ registeredDeck q := by
  have H : AnalyticAt ℝ (fun a : MovingInput=>deckLinear a+((0,0,0,2*Real.pi),0)) q :=
    (deckLinear.analyticAt q).add analyticAt_const
  refine H.congr (.of_forall fun a=>?_ )
  ext <;> simp [deckLinear,registeredDeck,ct,cx,cy,cz,originalRegisteredOffsetTwist]
theorem native_registered_deck_inv_analytic (q : MovingInput) : AnalyticAt ℝ registeredDeckInverse q := by
  have H : AnalyticAt ℝ (fun a : MovingInput=>deckLinear a-((0,0,0,2*Real.pi),0)) q :=
    (deckLinear.analyticAt q).sub analyticAt_const
  refine H.congr (.of_forall fun a=>?_ )
  ext <;> simp [deckLinear,registeredDeckInverse,ct,cx,cy,cz,originalRegisteredOffsetTwist]
theorem native_deck_left (q : MovingInput) : registeredDeckInverse (registeredDeck q)=q := by
  apply Prod.ext
  · simp [registeredDeckInverse,registeredDeck,ct,cx,cz,cy]
  · exact original_registered_offset_twist_involutive q.2
theorem native_deck_right (q : MovingInput) : registeredDeck (registeredDeckInverse q)=q := by
  apply Prod.ext
  · simp [registeredDeckInverse,registeredDeck,ct,cx,cz,cy]
  · exact original_registered_offset_twist_involutive q.2

variable {I : Type*} [Fintype I]
theorem original_actual_stage_registered_affine_return
    (p : ChartParameters) (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace)
    (F : CKLowerRhs StageSpace MovingInput I) (X₀ V₀ : StageSpace→MovingInput)
    (hAhead : ∀ f q,nativeCKGood (nativeStageChart σ) u F X₀ V₀ f q →
      nativeCKGood (nativeStageChart σ) u F X₀ V₀ (registeredDeck ∘ f ∘ materialAngularDeckBack) (materialAngularDeck q))
    (hBack : ∀ f q,nativeCKGood (nativeStageChart σ) u F X₀ V₀ f q →
      nativeCKGood (nativeStageChart σ) u F X₀ V₀ (registeredDeckInverse ∘ f ∘ materialAngularDeck) (materialAngularDeckBack q))
    (hExists : ∀ y : ℝ, ∃ A : MaterialAnalyticCauchyPatch
      (nativeCKGood (nativeStageChart σ) u F X₀ V₀), A.y=y) :
    ∃ (ρ : ℝ) (f : LiftedTube→MovingInput), 0<ρ ∧
      ∀ q∈ball (0:Lateral) ρ×ˢ(univ:Set ℝ), AnalyticAt ℝ f q ∧
        nativeCKGood (nativeStageChart σ) u F X₀ V₀ f q ∧
        f (materialAngularDeck q)=registeredDeck (f q) ∧
        movingLaboratory p (f (materialAngularDeck q))=movingLaboratory p (f q) ∧
        movingU p (f (materialAngularDeck q))=movingU p (f q)*Ws := by
  let G:=nativeCKGood (nativeStageChart σ) u F X₀ V₀
  have Cov : AnalyticDeckCovariance G registeredDeck registeredDeckInverse :=
    ⟨native_registered_deck_analytic,native_registered_deck_inv_analytic,hAhead,hBack⟩
  obtain ⟨r,R,C⟩:=analytic_CK_uniform_full_circle Cov hExists
  have U:=native_CK_glue_unique (nativeStageChart σ) (stages_keep_initial_circle σ) u F X₀ V₀
  have L:=native_CK_glue_local (nativeStageChart σ) u F X₀ V₀
  refine ⟨r,gluedCauchy G,R,?_⟩
  intro q Q
  obtain ⟨A,B⟩:=original_CK_analytic_glue U L q (C Q)
  have D:=analytic_CK_glue_true_deck U Cov (C Q)
  have J := literal_registered_field_right_return p (gluedCauchy G q)
  exact ⟨A,B,D,D ▸ J.1,D ▸ J.2⟩

#print axioms true_registered_state_deck_affine
#print axioms native_registered_deck_analytic
#print axioms native_registered_deck_inv_analytic
#print axioms native_deck_left
#print axioms native_deck_right
#print axioms original_actual_stage_registered_affine_return
end
end SAQG.Sections.Gravity.MaterialExterior
