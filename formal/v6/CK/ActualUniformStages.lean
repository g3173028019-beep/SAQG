import CK.ActualSpatialAdmissibleExistence
/-! Witness construction plugs directly into the original radius and
registered-return proof. There is no supplied solution, uniqueness
proof, local patch, or radius. The physical seam contract stays explicit. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference
open Filter Set Metric Matrix
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024

theorem native_registered_lower_gate_is_germ_local
    {I : Type*} [Fintype I] (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace)
    (p : ChartParameters) (r : SourceArgs I→LowerCKJet) (N : TX StageSpace→Tangent) :
    MaterialGoodGermLocal (nativeRegisteredLowerGate σ u p r N) := by
  intro f g q H M
  let C:=nativeStageChart σ
  let a:=C q
  let X:=f ∘ C.symm
  let Y:=g ∘ C.symm
  have T : Tendsto C.symm (𝓝 a) (𝓝 (C.symm a)) := C.symm.continuous.continuousAt.tendsto
  rw [show C.symm a=q from C.symm_apply_apply q] at T
  have Ieq : X=ᶠ[𝓝 a]Y := T.eventually (show ∀ᶠ b in 𝓝 q,f b=g b from H)
  have J (d : TX StageSpace) : readPartial X d=ᶠ[𝓝 a]readPartial Y d :=
    (Ieq.fderiv (𝕜:=ℝ)).mono fun _ h=>congrArg (fun L : TX StageSpace→L[ℝ]MovingInput=>L d) h
  have K : physExt u X=ᶠ[𝓝 a]physExt u Y := by
    have L : ∀ᶠ b in 𝓝 a,∀ i,readPartial X (transverseAxis (u i)) b=readPartial Y (transverseAxis (u i)) b :=
      Filter.eventually_all.mpr (fun i=>J (transverseAxis (u i)))
    filter_upwards [Ieq,J evolutionAxis,L] with b x v w
    exact Prod.ext x (Prod.ext v (funext w))
  have S : state (physExt u X) a=state (physExt u Y) a := by
    unfold state spaceDeriv
    rw [K.eq_of_nhds,K.fderiv_eq (𝕜:=ℝ)]
  change physicalRegisteredLowerGate p (r (readArgs u (state (physExt u X) a))) (N a) at M
  change physicalRegisteredLowerGate p (r (readArgs u (state (physExt u Y) a))) (N a)
  rwa [←S]

theorem original_temporal_registered_return_from_measured_initial_rows
    (p : ChartParameters) (g : TX StageSpace→CKForcing) (N : TX StageSpace→Tangent)
    (X₀ V₀ : StageSpace→MovingInput)
    (XH : ∀ y : ℝ,AnalyticAt ℝ X₀ (angularCenter tOriginalOrder y))
    (VH : ∀ y : ℝ,AnalyticAt ℝ V₀ (angularCenter tOriginalOrder y))
    (M : ∀ y : ℝ,TemporalMeasuredInitial p g N X₀ V₀ y)
    (Cov : AnalyticDeckCovariance (fun f q=>tNativeGood p g N X₀ V₀ f q ∧ temporalNativeAdmissible p N f q)
      registeredDeck registeredDeckInverse) :
    ∃ (ρ : ℝ) (f : LiftedTube→MovingInput),0<ρ ∧
      ∀ q∈ball (0:Lateral) ρ×ˢ(univ:Set ℝ),AnalyticAt ℝ f q ∧
        (tNativeGood p g N X₀ V₀ f q ∧ temporalNativeAdmissible p N f q) ∧
        f (materialAngularDeck q)=registeredDeck (f q) ∧
        movingLaboratory p (f (materialAngularDeck q))=movingLaboratory p (f q) ∧
        movingU p (f (materialAngularDeck q))=movingU p (f q)*Ws := by
  apply original_temporal_admissible_registered_return p g N X₀ V₀ Cov
  intro y
  exact original_actual_temporal_admissible_patch_from_measured_initial_rows p g N X₀ V₀ y (XH y) (VH y) (M y)

theorem original_native_registered_return_from_measured_lower_data
    {I : Type*} [Fintype I] (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace)
    (p : ChartParameters) (j : SourceArgs I→LowerCKJet) (N : TX StageSpace→Tangent)
    (F : CKLowerRhs StageSpace MovingInput I) (X₀ V₀ : StageSpace→MovingInput)
    (XH : ∀ y : ℝ,AnalyticAt ℝ X₀ (angularCenter σ y)) (VH : ∀ y : ℝ,AnalyticAt ℝ V₀ (angularCenter σ y))
    (R : ∀ y : ℝ,let a:=readArgs u (initialStageState u X₀ V₀ (angularCenter σ y))
      AnalyticCKJetAt j a ∧ MeasuredLowerInitial p j (fun q=>N q.1) a ∧ AnalyticAt ℝ (flatRhs F) a)
    (Cov : AnalyticDeckCovariance (fun f q=>nativeCKGood (nativeStageChart σ) u F X₀ V₀ f q ∧
      nativeRegisteredLowerGate σ u p j N f q) registeredDeck registeredDeckInverse) :
    ∃ (ρ : ℝ) (f : LiftedTube→MovingInput),0<ρ ∧
      ∀ q∈ball (0:Lateral) ρ×ˢ(univ:Set ℝ),AnalyticAt ℝ f q ∧
        (nativeCKGood (nativeStageChart σ) u F X₀ V₀ f q ∧ nativeRegisteredLowerGate σ u p j N f q) ∧
        f (materialAngularDeck q)=registeredDeck (f q) ∧
        movingLaboratory p (f (materialAngularDeck q))=movingLaboratory p (f q) ∧
        movingU p (f (materialAngularDeck q))=movingU p (f q)*Ws := by
  apply original_stage_actual_admissible_return p σ u F X₀ V₀ (nativeRegisteredLowerGate σ u p j N)
    (native_registered_lower_gate_is_germ_local σ u p j N) Cov
  intro y
  exact original_native_patch_from_measured_lower_data σ u p j N F X₀ V₀ y (XH y) (VH y) (R y)

#print axioms native_registered_lower_gate_is_germ_local
#print axioms original_temporal_registered_return_from_measured_initial_rows
#print axioms original_native_registered_return_from_measured_lower_data
end
end SAQG.Sections.Gravity.MaterialExterior
