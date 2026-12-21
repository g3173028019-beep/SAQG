import Gravity.MaterialCKParameterCircleNative
import CK.ActualStagePatches
import CK.RegisteredReturns
/-! Joint passive parameters for the original axial, meridional and
temporal stages; the angle and true affine field return are unchanged. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder ParameterCircle
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference
open Filter Set Metric Matrix ContinuousLinearMap
open scoped Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024

/-- δ, ε and the two components of τ, with all other controls fixed. -/
abbrev PreparationParameters := ℝ × ℝ × ℝ × ℝ
abbrev JointLift := (Lateral × PreparationParameters) × ℝ
abbrev JointTransverse := StageSpace × PreparationParameters

def nativeParameterAxis (σ : Equiv.Perm (Fin 3)) : JointLift ≃ₗ[ℝ] TX JointTransverse where
  toFun q :=
    let v := nativeStageChart σ (q.1.1,q.2)
    (v.1,v.2,q.1.2)
  invFun q :=
    let v := (nativeStageChart σ).symm (q.1,q.2.1)
    ((v.1,q.2.2),v.2)
  left_inv q := by
    have H := (nativeStageChart σ).symm_apply_apply (q.1.1,q.2)
    change (((((nativeStageChart σ).symm (nativeStageChart σ (q.1.1,q.2))).1),q.1.2),
      ((nativeStageChart σ).symm (nativeStageChart σ (q.1.1,q.2))).2) = q
    rw [H]
  right_inv q := by
    have H := (nativeStageChart σ).apply_symm_apply (q.1,q.2.1)
    change ((nativeStageChart σ ((nativeStageChart σ).symm (q.1,q.2.1))).1,
      (nativeStageChart σ ((nativeStageChart σ).symm (q.1,q.2.1))).2,q.2.2) = q
    rw [H]
  map_add' p q := by
    have H : ((p + q).1.1,(p + q).2) = (p.1.1,p.2) + (q.1.1,q.2) := rfl
    change ((nativeStageChart σ ((p+q).1.1,(p+q).2)).1,
      (nativeStageChart σ ((p+q).1.1,(p+q).2)).2,(p+q).1.2) = _
    rw [H, map_add]
    rfl
  map_smul' a p := by
    have H : ((a • p).1.1,(a • p).2) = a • (p.1.1,p.2) := rfl
    change ((nativeStageChart σ ((a • p).1.1,(a • p).2)).1,
      (nativeStageChart σ ((a • p).1.1,(a • p).2)).2,(a • p).1.2) = _
    rw [H, map_smul]
    rfl

def nativeParameterChart (σ : Equiv.Perm (Fin 3)) : JointLift ≃L[ℝ] TX JointTransverse :=
  (nativeParameterAxis σ).toContinuousLinearEquiv

theorem parameter_chart_keeps_initial_circle (σ : Equiv.Perm (Fin 3)) (y : ℝ) :
    (nativeParameterChart σ (0,y)).1=0 :=
  stages_keep_initial_circle σ y

def freezeNativeHistory (f : JointLift → MovingInput) (k : PreparationParameters) :
    LiftedTube → MovingInput :=
  fun q => f ((q.1,k),q.2)

theorem frozen_native_eq_parameter_fibre (σ : Equiv.Perm (Fin 3)) (f : JointLift → MovingInput)
    (k : PreparationParameters) :
    freezeNativeHistory f k ∘ (nativeStageChart σ).symm =
      parameterFibre (f ∘ (nativeParameterChart σ).symm) k := rfl

theorem freeze_commutes_with_registered_angle_translation (f : JointLift → MovingInput)
    (k : PreparationParameters) (q : LiftedTube) :
    freezeNativeHistory f k (materialAngularDeck q) =
      f (ParameterCircle.deck ((q.1,k),q.2)) := rfl

section Equation
variable {I : Type*} [Fintype I]

abbrev ParameterStageRhs (I : Type*) :=
  PreparationParameters → CKLowerRhs StageSpace MovingInput I

/-- The actual axial solver, with the original columns, not a parameter
derivative introduced into its measured Gram and mark rows. -/
def axialParameterRhs (p : ChartParameters)
    (r : PreparationParameters → TX StageSpace → LowerCKJet)
    (g : PreparationParameters → TX StageSpace → SpatialStageForcing)
    (N : PreparationParameters → TX StageSpace → Tangent)
    (c : PreparationParameters → TX StageSpace → Fin 8 → ℝ) : ParameterStageRhs Unit :=
  fun k => originalZStageFirstRhs p (r k) (g k) (N k) (c k)

def meridionalParameterRhs (p : ChartParameters)
    (r : PreparationParameters → TX StageSpace → LowerCKJet)
    (g : PreparationParameters → TX StageSpace → SpatialStageForcing)
    (N : PreparationParameters → TX StageSpace → Tangent)
    (c : PreparationParameters → TX StageSpace → Fin 5 → ℝ) : ParameterStageRhs (Fin 2) :=
  fun k => originalXStageFirstRhs p (r k) (g k) (N k) (c k)

def temporalParameterRhs (p : ChartParameters)
    (g : PreparationParameters → TX StageSpace → CKForcing)
    (N : PreparationParameters → TX StageSpace → Tangent) : ParameterStageRhs (Fin 3) :=
  fun k => actualTemporalCkRhs p (g k) (N k)

def NativeParameterGood (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace) (F : ParameterStageRhs I)
    (a b : JointTransverse→MovingInput)
    (B : Set (ExtState JointTransverse MovingInput I)) (f : JointLift → MovingInput) (q : JointLift) : Prop :=
  JointGood (nativeParameterChart σ) (passiveDir u) (passiveRhs F) a b f q ∧
    ParameterCircle.nativeStateGate (nativeParameterChart σ) (passiveDir u) B f q

/-- The actual affine return acts only on the physical field, not on
δ, ε or τ. The hypotheses are transport of the solved equations and
of the selected Cauchy data, not equality of any constructed solutions. -/
theorem actual_joint_registered_parameter_solution
    (p : ChartParameters) (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace) (F : ParameterStageRhs I)
    (a b : JointTransverse→MovingInput) (B : Set (ExtState JointTransverse MovingInput I)) (hB : IsOpen B)
    (Ha : ∀ y : ℝ, AnalyticAt ℝ a (angularCenter σ y, 0))
    (Hb : ∀ y : ℝ, AnalyticAt ℝ b (angularCenter σ y, 0))
    (HE : ∀ y : ℝ, AnalyticAt ℝ (flatRhs (passiveRhs F))
      (readArgs (passiveDir u) (initialState (passiveDir u) a b (angularCenter σ y,0))))
    (HM : ∀ y : ℝ, initialState (passiveDir u) a b (angularCenter σ y,0) ∈ B)
    (HF : ∀ f q, NativeParameterGood σ u F a b B f q →
      NativeParameterGood σ u F a b B (registeredDeck ∘ f ∘ ParameterCircle.deckBack)
        (ParameterCircle.deck q))
    (HR : ∀ f q, NativeParameterGood σ u F a b B f q →
      NativeParameterGood σ u F a b B (registeredDeckInverse ∘ f ∘ ParameterCircle.deck)
        (ParameterCircle.deckBack q)) :
    ∃ r > (0 : ℝ), ∃ f : JointLift → MovingInput,
      ∀ q ∈ ball (0 : Lateral × PreparationParameters) r ×ˢ (univ : Set ℝ),
        AnalyticAt ℝ f q ∧ NativeParameterGood σ u F a b B f q ∧
        f (ParameterCircle.deck q) = registeredDeck (f q) ∧
        movingLaboratory p (f (ParameterCircle.deck q)) = movingLaboratory p (f q) ∧
        movingU p (f (ParameterCircle.deck q)) = movingU p (f q)*Ws := by
  let C := nativeParameterChart σ
  have Hcenter (y : ℝ) : (C (0,y)).2 = (angularCenter σ y,0) := rfl
  have CV : DeckCovariance (NativeParameterGood σ u F a b B) registeredDeck registeredDeckInverse :=
    ⟨native_registered_deck_analytic,native_registered_deck_inv_analytic,HF,HR⟩
  obtain ⟨r,hr,f,hf⟩ := jointly_registered_CK_tube C (parameter_chart_keeps_initial_circle σ)
    (passiveDir u) (passiveRhs F) a b B hB
    (fun y => Hcenter y ▸ Ha y) (fun y => Hcenter y ▸ Hb y)
    (fun y => Hcenter y ▸ HE y) (fun y => Hcenter y ▸ HM y) CV
  refine ⟨r,hr,f,?_⟩
  intro q hq
  have H := hf q hq
  have J := literal_registered_field_right_return p (f q)
  exact ⟨H.1,⟨H.2.1,H.2.2.1⟩,H.2.2.2,H.2.2.2 ▸ J.1,H.2.2.2 ▸ J.2⟩

/-- On every fixed nearby preparation, the history in the original
native stage coordinates solves precisely the manuscript equation
and realizes both original Cauchy traces. In particular this holds
for F chosen as the literal axial, meridional or temporal RHS above. -/
theorem actual_parameter_stage_physical_equation_and_trace
    (σ : Equiv.Perm (Fin 3)) (u : I → StageSpace) (F : ParameterStageRhs I)
    (a b : JointTransverse → MovingInput) (B : Set (ExtState JointTransverse MovingInput I))
    (f : JointLift → MovingInput) (k : PreparationParameters) (q : LiftedTube)
    (ha : AnalyticAt ℝ f ((q.1,k),q.2))
    (h : NativeParameterGood σ u F a b B f ((q.1,k),q.2)) :
    let X := freezeNativeHistory f k ∘ (nativeStageChart σ).symm
    let w := nativeStageChart σ q
    AnalyticAt ℝ X w ∧ CKSecondOrderAt u (F k) X w ∧
      (w.1 = 0 → X w = a (w.2,k) ∧ readPartial X evolutionAxis w = b (w.2,k)) := by
  let C := nativeParameterChart σ
  let w := nativeStageChart σ q
  let Y := f ∘ C.symm
  let X := freezeNativeHistory f k ∘ (nativeStageChart σ).symm
  have E : X = parameterFibre Y k := frozen_native_eq_parameter_fibre σ f k
  have d : C ((q.1,k),q.2) = fixedParameter k w := rfl
  have YH : AnalyticAt ℝ Y (fixedParameter k w) := by
    have t : C.symm (fixedParameter k w) = ((q.1,k),q.2) := d ▸ C.symm_apply_apply _
    exact (show AnalyticAt ℝ f (C.symm (fixedParameter k w)) from t ▸ ha).comp (C.symm.analyticAt _)
  have G : JointGood C (passiveDir u) (passiveRhs F) a b f ((q.1,k),q.2) := h.1
  change CKSecondOrderAt (passiveDir u) (passiveRhs F) Y (fixedParameter k w) ∧
    _ ∧ (w.1 = 0 → Y (fixedParameter k w) = a (w.2,k) ∧
       readPartial Y evolutionAxis (fixedParameter k w) = b (w.2,k)) at G
  change AnalyticAt ℝ X w ∧ CKSecondOrderAt u (F k) X w ∧
    (w.1 = 0 → X w = a (w.2,k) ∧ readPartial X evolutionAxis w = b (w.2,k))
  rw [E]
  refine ⟨YH.comp (fixed_parameter_analytic k w),
    (parameter_fibre_satisfies_literal_second_order u F k YH).mpr G.1, ?_⟩
  intro hw
  have H := G.2.2 hw
  exact ⟨H.1, (parameter_fibre_partial k evolutionAxis YH.differentiableAt).trans H.2⟩

end Equation

#print axioms parameter_chart_keeps_initial_circle
#print axioms frozen_native_eq_parameter_fibre
#print axioms freeze_commutes_with_registered_angle_translation
#print axioms actual_joint_registered_parameter_solution
#print axioms actual_parameter_stage_physical_equation_and_trace
end
end SAQG.Sections.Gravity.MaterialExterior
