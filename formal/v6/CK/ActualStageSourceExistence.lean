import CK.ActualStagePatches
import CK.StrictDeck
import Gravity.MaterialCKTemporalJoint
/-! The actual z, x and t solved source equations have local analytic
Cauchy patches under their genuine analytic/regular row data. The solved
ordinary RHS is derived, not an assumed patch or abstract equation. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open Filter Set Metric Matrix
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1950000

abbrev SourceArgs (I : Type*) := CKArguments StageSpace MovingInput I
def zSourcePacked (r : TX StageSpace→LowerCKJet) (a : SourceArgs Unit) : LowerCKJet :=
  packZCauchyKnown (r a.1) ⟨a.2.1,a.2.2.1,a.2.2.2.1 (),a.2.2.2.2.1 () (),
    a.2.2.2.2.2 (),a.2.2.2.2.2 ()⟩
def xSourcePacked (r : TX StageSpace→LowerCKJet) (a : SourceArgs (Fin 2)) : LowerCKJet :=
  packXCauchyKnown (r a.1) ⟨a.2.1,a.2.2.2.1 0,a.2.2.1,a.2.2.2.1 1,
    a.2.2.2.2.1 0 0,a.2.2.2.2.1 0 1,a.2.2.2.2.1 1 0,a.2.2.2.2.1 1 1,
    a.2.2.2.2.2 0,a.2.2.2.2.2 0,a.2.2.2.2.2 1,a.2.2.2.2.2 1⟩
def zInitialArgs (X₀ V₀ : StageSpace→MovingInput) (y : ℝ) : SourceArgs Unit :=
  readArgs (fun _ : Unit=>yStage) (initialStageState (fun _ : Unit=>yStage) X₀ V₀ (angularCenter zOriginalOrder y))
def xInitialArgs (X₀ V₀ : StageSpace→MovingInput) (y : ℝ) : SourceArgs (Fin 2) :=
  readArgs radialStages (initialStageState radialStages X₀ V₀ (angularCenter xOriginalOrder y))
def tInitialArgs (X₀ V₀ : StageSpace→MovingInput) (y : ℝ) : SourceArgs (Fin 3) :=
  readArgs temporalStages (initialStageState temporalStages X₀ V₀ (angularCenter tOriginalOrder y))

theorem original_actual_z_analytic_native_patch
    (p : ChartParameters) (r : TX StageSpace→LowerCKJet) (g : TX StageSpace→SpatialStageForcing)
    (N : TX StageSpace→Tangent) (c : TX StageSpace→Fin 8→ℝ) (X₀ V₀ : StageSpace→MovingInput) (y : ℝ)
    (XH : AnalyticAt ℝ X₀ (angularCenter zOriginalOrder y)) (VH : AnalyticAt ℝ V₀ (angularCenter zOriginalOrder y))
    (h : let a:=zInitialArgs X₀ V₀ y; let j:=zSourcePacked r
      AnalyticCKJetAt j a ∧ AnalyticTangent (fun q : SourceArgs Unit=>N q.1) a ∧
      AnalyticSpatialForcingAt (fun q : SourceArgs Unit=>g q.1) a ∧
      (∀ i,AnalyticAt ℝ (fun q : SourceArgs Unit=>c q.1 i) a) ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j a).point ∧
      AnalyticAt ℝ (movingActualMark p) ((j a).point,(j a).spatialRate 2) ∧
      (offsetDecodedMatrix p (j a).point).det≠0 ∧ (analyticCKMatrix p (j a) (N a.1)).det≠0) :
    ∃ A : MaterialAnalyticCauchyPatch (zNativeGood p r g N c X₀ V₀),A.y=y := by
  obtain ⟨hj,hN,hg,hc,hF,hM,hD,hR⟩:=h
  have A:= (original_CK_actual_spatial_solved_joint_analytic p hj hN hg hc
    (cX:=fun _ _=>0) (fun _=>analyticAt_const) hF hM hD hR).1
  exact original_native_patch_without_external_existence zOriginalOrder (fun _ : Unit=>yStage)
    (originalZStageFirstRhs p r g N c) X₀ V₀ y XH VH A

theorem original_actual_x_analytic_native_patch
    (p : ChartParameters) (r : TX StageSpace→LowerCKJet) (g : TX StageSpace→SpatialStageForcing)
    (N : TX StageSpace→Tangent) (c : TX StageSpace→Fin 5→ℝ) (X₀ V₀ : StageSpace→MovingInput) (y : ℝ)
    (XH : AnalyticAt ℝ X₀ (angularCenter xOriginalOrder y)) (VH : AnalyticAt ℝ V₀ (angularCenter xOriginalOrder y))
    (h : let a:=xInitialArgs X₀ V₀ y; let j:=xSourcePacked r
      AnalyticCKJetAt j a ∧ AnalyticTangent (fun q : SourceArgs (Fin 2)=>N q.1) a ∧
      AnalyticSpatialForcingAt (fun q : SourceArgs (Fin 2)=>g q.1) a ∧
      (∀ i,AnalyticAt ℝ (fun q : SourceArgs (Fin 2)=>c q.1 i) a) ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j a).point ∧
      AnalyticAt ℝ (movingActualMark p) ((j a).point,(j a).spatialRate 2) ∧
      (offsetDecodedMatrix p (j a).point).det≠0 ∧ (analyticCKMatrix p (j a) (N a.1)).det≠0) :
    ∃ A : MaterialAnalyticCauchyPatch (xNativeGood p r g N c X₀ V₀),A.y=y := by
  obtain ⟨hj,hN,hg,hc,hF,hM,hD,hR⟩:=h
  have A:=(original_CK_actual_spatial_solved_joint_analytic p hj hN hg
    (cZ:=fun _ _=>0) (fun _=>analyticAt_const) hc hF hM hD hR).2
  exact original_native_patch_without_external_existence xOriginalOrder radialStages
    (originalXStageFirstRhs p r g N c) X₀ V₀ y XH VH A

theorem original_actual_t_analytic_native_patch
    (p : ChartParameters) (g : TX StageSpace→CKForcing) (N : TX StageSpace→Tangent)
    (X₀ V₀ : StageSpace→MovingInput) (y : ℝ)
    (XH : AnalyticAt ℝ X₀ (angularCenter tOriginalOrder y)) (VH : AnalyticAt ℝ V₀ (angularCenter tOriginalOrder y))
    (h : let a:=tInitialArgs X₀ V₀ y; let j:=temporalArgsLower (P:=StageSpace)
      AnalyticCKJetAt j a ∧ AnalyticTangent (fun q : SourceArgs (Fin 3)=>N q.1) a ∧
      AnalyticCKForcingAt (fun q : SourceArgs (Fin 3)=>g q.1) a ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j a).point ∧
      AnalyticAt ℝ (movingActualMark p) ((j a).point,(j a).spatialRate 2) ∧
      (offsetDecodedMatrix p (j a).point).det≠0 ∧ (analyticCKMatrix p (j a) (N a.1)).det≠0) :
    ∃ A : MaterialAnalyticCauchyPatch (tNativeGood p g N X₀ V₀),A.y=y := by
  obtain ⟨hj,hN,hg,hF,hM,hD,hR⟩:=h
  exact original_native_patch_without_external_existence tOriginalOrder temporalStages
    (actualTemporalCkRhs p g N) X₀ V₀ y XH VH
    (original_CK_actual_temporal_solved_joint_analytic p hj hg hN hF hM hD hR)

#print axioms original_actual_z_analytic_native_patch
#print axioms original_actual_x_analytic_native_patch
#print axioms original_actual_t_analytic_native_patch
end
end SAQG.Sections.Gravity.MaterialExterior
