import CK.NativeAxes
import CK.ActualSpatial
import CK.ActualTemporal
/-! Given pointwise analytic witnesses to the actual stage and covariance of
the prescribed data, the common tube and exact output angular return follow
without an external uniqueness obligation. -/
open scoped Topology Matrix.Norms.Operator
open Set Metric Filter
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder
noncomputable section
set_option maxHeartbeats 750000
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype I]
theorem original_native_stage_full_circle
    (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace) (F : CKLowerRhs StageSpace E I)
    (X₀ V₀ : StageSpace→E) (T : E→L[ℝ]E)
    (hDeck : MaterialCauchyDeckCovariance (nativeCKGood (nativeStageChart σ) u F X₀ V₀) T)
    (hExists : ∀ y : ℝ, ∃ A : MaterialAnalyticCauchyPatch
      (nativeCKGood (nativeStageChart σ) u F X₀ V₀), A.y=y) :
    ∃ (r : ℝ) (f : LiftedTube→E), 0<r ∧
      ∀ p∈ball (0:Lateral) r×ˢ(univ:Set ℝ), AnalyticAt ℝ f p ∧
        nativeCKGood (nativeStageChart σ) u F X₀ V₀ f p ∧ f (materialAngularDeck p)=T (f p) := by
  obtain ⟨r,R,C⟩ := original_CK_uniform_full_circle hDeck hExists
  let G:=nativeCKGood (nativeStageChart σ) u F X₀ V₀
  refine ⟨r,gluedCauchy G,R,?_⟩
  intro p M
  have H:=native_CK_analytically_glued (nativeStageChart σ) (stages_keep_initial_circle σ) u F X₀ V₀ p (C M)
  exact ⟨H.1,H.2,original_CK_glue_true_deck
    (native_CK_glue_unique (nativeStageChart σ) (stages_keep_initial_circle σ) u F X₀ V₀) hDeck (C M)⟩

def yStage : StageSpace := (0,0,1)
def radialStages : Fin 2→StageSpace := ![(0,1,0),yStage]
def temporalStages : Fin 3→StageSpace := ![(1,0,0),(0,1,0),yStage]
def zOriginalOrder : Equiv.Perm (Fin 3) := Equiv.swap 0 2
def xOriginalOrder : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def tOriginalOrder : Equiv.Perm (Fin 3) := Equiv.refl _

def zNativeGood (p : ChartParameters) (r : TX StageSpace→LowerCKJet) (g : TX StageSpace→SpatialStageForcing)
    (N : TX StageSpace→Tangent) (c : TX StageSpace→Fin 8→ℝ) (X₀ V₀ : StageSpace→MovingInput) :=
  nativeCKGood (nativeStageChart zOriginalOrder) (fun _ : Unit=>yStage) (originalZStageFirstRhs p r g N c) X₀ V₀
def xNativeGood (p : ChartParameters) (r : TX StageSpace→LowerCKJet) (g : TX StageSpace→SpatialStageForcing)
    (N : TX StageSpace→Tangent) (c : TX StageSpace→Fin 5→ℝ) (X₀ V₀ : StageSpace→MovingInput) :=
  nativeCKGood (nativeStageChart xOriginalOrder) radialStages (originalXStageFirstRhs p r g N c) X₀ V₀
def tNativeGood (p : ChartParameters) (g : TX StageSpace→CKForcing)
    (N : TX StageSpace→Tangent) (X₀ V₀ : StageSpace→MovingInput) :=
  nativeCKGood (nativeStageChart tOriginalOrder) temporalStages (actualTemporalCkRhs p g N) X₀ V₀

theorem original_z_full_circle_without_external_uniqueness
    (p : ChartParameters) (r : TX StageSpace→LowerCKJet) (g : TX StageSpace→SpatialStageForcing)
    (N : TX StageSpace→Tangent) (c : TX StageSpace→Fin 8→ℝ) (X₀ V₀ : StageSpace→MovingInput)
    (T : MovingInput→L[ℝ]MovingInput)
    (hDeck : MaterialCauchyDeckCovariance (zNativeGood p r g N c X₀ V₀) T)
    (hExists : ∀ y : ℝ, ∃ A : MaterialAnalyticCauchyPatch (zNativeGood p r g N c X₀ V₀), A.y=y) :
    ∃ (ρ : ℝ) (f : LiftedTube→MovingInput), 0<ρ ∧
      ∀ q∈ball (0:Lateral) ρ×ˢ(univ:Set ℝ), AnalyticAt ℝ f q ∧
        zNativeGood p r g N c X₀ V₀ f q ∧ f (materialAngularDeck q)=T (f q) :=
  original_native_stage_full_circle _ _ _ _ _ T hDeck hExists

theorem original_x_full_circle_without_external_uniqueness
    (p : ChartParameters) (r : TX StageSpace→LowerCKJet) (g : TX StageSpace→SpatialStageForcing)
    (N : TX StageSpace→Tangent) (c : TX StageSpace→Fin 5→ℝ) (X₀ V₀ : StageSpace→MovingInput)
    (T : MovingInput→L[ℝ]MovingInput)
    (hDeck : MaterialCauchyDeckCovariance (xNativeGood p r g N c X₀ V₀) T)
    (hExists : ∀ y : ℝ, ∃ A : MaterialAnalyticCauchyPatch (xNativeGood p r g N c X₀ V₀), A.y=y) :
    ∃ (ρ : ℝ) (f : LiftedTube→MovingInput), 0<ρ ∧
      ∀ q∈ball (0:Lateral) ρ×ˢ(univ:Set ℝ), AnalyticAt ℝ f q ∧
        xNativeGood p r g N c X₀ V₀ f q ∧ f (materialAngularDeck q)=T (f q) :=
  original_native_stage_full_circle _ _ _ _ _ T hDeck hExists

theorem original_t_full_circle_without_external_uniqueness
    (p : ChartParameters) (g : TX StageSpace→CKForcing)
    (N : TX StageSpace→Tangent) (X₀ V₀ : StageSpace→MovingInput)
    (T : MovingInput→L[ℝ]MovingInput)
    (hDeck : MaterialCauchyDeckCovariance (tNativeGood p g N X₀ V₀) T)
    (hExists : ∀ y : ℝ, ∃ A : MaterialAnalyticCauchyPatch (tNativeGood p g N X₀ V₀), A.y=y) :
    ∃ (ρ : ℝ) (f : LiftedTube→MovingInput), 0<ρ ∧
      ∀ q∈ball (0:Lateral) ρ×ˢ(univ:Set ℝ), AnalyticAt ℝ f q ∧
        tNativeGood p g N X₀ V₀ f q ∧ f (materialAngularDeck q)=T (f q) :=
  original_native_stage_full_circle _ _ _ _ _ T hDeck hExists
#print axioms original_native_stage_full_circle
#print axioms original_z_full_circle_without_external_uniqueness
#print axioms original_x_full_circle_without_external_uniqueness
#print axioms original_t_full_circle_without_external_uniqueness
end
end SAQG.Sections.Gravity.MaterialExterior
