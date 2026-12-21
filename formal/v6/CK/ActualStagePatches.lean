import CK.ActualSecondOrderExistence
import CK.FullCircle
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
/-! Actual pointwise analytic CK patches on the native angular charts.
Open physical lower-jet gates are propagated from the prescribed data;
they are never inferred from analyticity of the solved right hand side. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder
open Filter Set Metric Matrix
open scoped Topology
noncomputable section
set_option maxHeartbeats 1650000
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

abbrev GateState (E I : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] :=
  ExtState StageSpace E I
def nativeStateGate (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace) (B : Set (GateState E I))
    (f : LiftedTube→E) (p : LiftedTube) : Prop :=
  state (physExt u (f ∘ (nativeStageChart σ).symm)) ((nativeStageChart σ) p)∈B
def initialStageState (u : I→StageSpace) (X₀ V₀ : StageSpace→E) (x : StageSpace) : GateState E I :=
  ((0,x),materialInitialExt u X₀ V₀ x,fderiv ℝ (materialInitialExt u X₀ V₀) x)
def angularCenter (σ : Equiv.Perm (Fin 3)) (y : ℝ) : StageSpace :=
  (nativeStageChart σ (0,y)).2

theorem original_native_patch_from_analytic_initial_germ
    (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace) (F : CKLowerRhs StageSpace E I)
    (X₀ V₀ : StageSpace→E) (y : ℝ) (B : Set (GateState E I)) (BO : IsOpen B)
    (XH : AnalyticAt ℝ X₀ (angularCenter σ y)) (VH : AnalyticAt ℝ V₀ (angularCenter σ y))
    (R : AnalyticAt ℝ (flatRhs F) (readArgs u (initialStageState u X₀ V₀ (angularCenter σ y))))
    (M : initialStageState u X₀ V₀ (angularCenter σ y)∈B) :
    ∃ A : MaterialAnalyticCauchyPatch (fun f p=>nativeCKGood (nativeStageChart σ) u F X₀ V₀ f p ∧
      nativeStateGate σ u B f p), A.y=y := by
  letI : FiniteDimensional ℝ (StageSpace→L[ℝ]Ext E I):=
    Module.Finite.equiv LinearMap.toContinuousLinearMap
  let C:=nativeStageChart σ
  let x:=angularCenter σ y
  have Q : C (0,y)=((0:ℝ),x) := Prod.ext (stages_keep_initial_circle σ y) rfl
  obtain ⟨X,AX,IX,IV,IS,P⟩:=actual_material_second_order_CK_local_existence u F X₀ V₀ x XH VH R
  let f:=X ∘ C
  have E : f ∘ C.symm=X := by funext q;exact congrArg X (C.apply_symm_apply q)
  have T : Tendsto C (𝓝 ((0:Lateral),y)) (𝓝 ((0:ℝ),x)) := Q ▸ C.continuous.continuousAt.tendsto
  have Tr : ∀ᶠ q : TX StageSpace in 𝓝 ((0:ℝ),x), q.1=0 →
      X q=X₀ q.2 ∧ readPartial X evolutionAxis q=V₀ q.2 := by
    have S : Tendsto Prod.snd (𝓝 ((0:ℝ),x)) (𝓝 x) := continuous_snd.continuousAt.tendsto
    filter_upwards [S.eventually IX,S.eventually IV] with q h j hq
    have J : (0,q.2)=q := Prod.ext hq.symm rfl
    rw [←J];exact ⟨h,j⟩
  have CB : ∀ᶠ q : TX StageSpace in 𝓝 ((0:ℝ),x),state (physExt u X) q∈B := by
    apply (state_analytic (physical_enlarged_analytic u AX)).continuousAt.tendsto
    apply BO.mem_nhds
    exact IS.symm ▸ M
  have N : ∀ᶠ q : LiftedTube in 𝓝 ((0:Lateral),y),
      AnalyticAt ℝ f q ∧ nativeCKGood C u F X₀ V₀ f q ∧ nativeStateGate σ u B f q := by
    filter_upwards [T.eventually AX.eventually_analyticAt,T.eventually P,T.eventually Tr,T.eventually CB]
      with q a p h b
    refine ⟨AnalyticAt.comp (f:=⇑C) (g:=X) a (C.analyticAt q),?_,?_⟩
    · unfold nativeCKGood
      rw [E];exact ⟨p.1,p.2,h⟩
    · unfold nativeStateGate
      change state (physExt u (f ∘ C.symm)) (C q)∈B
      rw [E];exact b
  obtain ⟨r,hr,S⟩:=Metric.mem_nhds_iff.mp N
  have Bsub : materialCauchyBox r y⊆ball ((0:Lateral),y) r:=by
    intro q h
    exact show max (dist q.1 0) (dist q.2 y)<r from max_lt h.1 h.2
  exact ⟨⟨r,y,hr,f,fun q h=>(S (Bsub h)).1,fun q h=>(S (Bsub h)).2⟩,rfl⟩

theorem original_native_patch_without_external_existence
    (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace) (F : CKLowerRhs StageSpace E I)
    (X₀ V₀ : StageSpace→E) (y : ℝ)
    (XH : AnalyticAt ℝ X₀ (angularCenter σ y)) (VH : AnalyticAt ℝ V₀ (angularCenter σ y))
    (R : AnalyticAt ℝ (flatRhs F) (readArgs u (initialStageState u X₀ V₀ (angularCenter σ y)))) :
    ∃ A : MaterialAnalyticCauchyPatch (nativeCKGood (nativeStageChart σ) u F X₀ V₀), A.y=y := by
  obtain ⟨A,H⟩:=original_native_patch_from_analytic_initial_germ σ u F X₀ V₀ y univ isOpen_univ XH VH R trivial
  exact ⟨⟨A.r,A.y,A.hr,A.solve,A.ana,fun p hp=>(A.good p hp).1⟩,H⟩

theorem original_native_full_circle_from_analytic_initial_germs
    (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace) (F : CKLowerRhs StageSpace E I)
    (X₀ V₀ : StageSpace→E) (T : E→L[ℝ]E)
    (XH : ∀ y : ℝ,AnalyticAt ℝ X₀ (angularCenter σ y))
    (VH : ∀ y : ℝ,AnalyticAt ℝ V₀ (angularCenter σ y))
    (R : ∀ y : ℝ,AnalyticAt ℝ (flatRhs F) (readArgs u (initialStageState u X₀ V₀ (angularCenter σ y))))
    (C : MaterialCauchyDeckCovariance (nativeCKGood (nativeStageChart σ) u F X₀ V₀) T) :
    ∃ (r : ℝ) (f : LiftedTube→E),0<r ∧
      ∀ p∈ball (0:Lateral) r×ˢ(univ:Set ℝ),AnalyticAt ℝ f p ∧
        nativeCKGood (nativeStageChart σ) u F X₀ V₀ f p ∧ f (materialAngularDeck p)=T (f p) :=
  original_native_stage_full_circle σ u F X₀ V₀ T C fun y=>
    original_native_patch_without_external_existence σ u F X₀ V₀ y (XH y) (VH y) (R y)

#print axioms original_native_patch_from_analytic_initial_germ
#print axioms original_native_patch_without_external_existence
#print axioms original_native_full_circle_from_analytic_initial_germs
end
end SAQG.Sections.Gravity.MaterialExterior
