import CK.ActualTemporalOpenExistence
/-! Physical registered z/x patches use the actual packed early lower
jets from their respective initial tables. Both completed ranks follow
from the same measured rank, before and after the literal deck. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder
open Filter Set Metric Matrix
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 1024

structure MeasuredLowerInitial {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (p : ChartParameters) (j : D→LowerCKJet) (N : D→Tangent) (a : D) : Prop where
  normal : AnalyticTangent N a
  field : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j a).point
  fieldDeck : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (registeredDeck (j a).point)
  mark : AnalyticAt ℝ (movingActualMark p) ((j a).point,(j a).spatialRate 2)
  markDeck : AnalyticAt ℝ (movingActualMark p) (markDeckPoint ((j a).point,(j a).spatialRate 2))
  decoder : (offsetDecodedMatrix p (j a).point).det≠0
  decoderDeck : (offsetDecodedMatrix p (registeredDeck (j a).point)).det≠0
  measured : (analyticCKMatrix p (j a) (N a)).det≠0

def physicalRegisteredLowerGate (p : ChartParameters) (j : LowerCKJet) (N : Tangent) : Prop :=
  DeckLowerAdmissibility p j ∧ (∀ v : MovingInput,ActualConnectionDeckNeighborhood p (j.point,v)) ∧
    (analyticCKMatrix p j N).det≠0 ∧
    (analyticCKMatrix p (registeredCKLowerJet j) (physicalDeckTangent N)).det≠0

theorem actual_early_completed_ranks_from_registered_gate (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (H : physicalRegisteredLowerGate p j N) :
    ((originalZCompleted p j N).det≠0 ∧ (originalXCompleted p j N).det≠0) ∧
    ((originalZCompleted p (registeredCKLowerJet j) (physicalDeckTangent N)).det≠0 ∧
      (originalXCompleted p (registeredCKLowerJet j) (physicalDeckTangent N)).det≠0) :=
  ⟨original_spatial_stage_completions_nonsingular p j N H.2.2.1,
   original_spatial_stage_completions_nonsingular p (registeredCKLowerJet j) (physicalDeckTangent N) H.2.2.2⟩

def nativeRegisteredLowerGate {I : Type*} [Fintype I] (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace)
    (p : ChartParameters) (r : SourceArgs I→LowerCKJet) (N : TX StageSpace→Tangent)
    (f : LiftedTube→MovingInput) (q : LiftedTube) : Prop :=
  let s:=state (physExt u (f ∘ (nativeStageChart σ).symm)) ((nativeStageChart σ) q)
  physicalRegisteredLowerGate p (r (readArgs u s)) (N s.1)

theorem original_native_patch_from_measured_lower_data
    {I : Type*} [Fintype I] (σ : Equiv.Perm (Fin 3)) (u : I→StageSpace)
    (p : ChartParameters) (j : SourceArgs I→LowerCKJet) (N : TX StageSpace→Tangent)
    (F : CKLowerRhs StageSpace MovingInput I) (X₀ V₀ : StageSpace→MovingInput) (y : ℝ)
    (XH : AnalyticAt ℝ X₀ (angularCenter σ y)) (VH : AnalyticAt ℝ V₀ (angularCenter σ y))
    (R : let a:=readArgs u (initialStageState u X₀ V₀ (angularCenter σ y))
      AnalyticCKJetAt j a ∧ MeasuredLowerInitial p j (fun q=>N q.1) a ∧ AnalyticAt ℝ (flatRhs F) a) :
    ∃ A : MaterialAnalyticCauchyPatch (fun f q=>nativeCKGood (nativeStageChart σ) u F X₀ V₀ f q ∧
      nativeRegisteredLowerGate σ u p j N f q),A.y=y := by
  let s:=initialStageState u X₀ V₀ (angularCenter σ y)
  let a:=readArgs u s
  let B : Set (GateState MovingInput I) := {w|physicalRegisteredLowerGate p (j (readArgs u w)) (N w.1)}
  obtain ⟨hj,H,K⟩:=R
  have Q : ∀ᶠ q in 𝓝 a,physicalRegisteredLowerGate p (j q) (N q.1) :=
    physical_registered_stage_admissibility_is_a_neighborhood p hj H.normal H.field H.fieldDeck
      H.mark H.markDeck H.decoder H.decoderDeck H.measured
  have A := rhs_arguments_analytic (P:=StageSpace) (E:=MovingInput) (I:=I) u s
  have Z : s∈interior B:=mem_interior_iff_mem_nhds.mpr (A.continuousAt.tendsto.eventually Q)
  obtain ⟨L,Le⟩:=original_native_patch_from_analytic_initial_germ σ u F X₀ V₀ y (interior B) isOpen_interior XH VH K Z
  exact ⟨⟨L.r,L.y,L.hr,L.solve,L.ana,fun q h=>⟨(L.good q h).1,interior_subset (L.good q h).2⟩⟩,Le⟩

theorem original_actual_z_admissible_patch_from_measured_initial_rows
    (p : ChartParameters) (r : TX StageSpace→LowerCKJet) (g : TX StageSpace→SpatialStageForcing)
    (N : TX StageSpace→Tangent) (c : TX StageSpace→Fin 8→ℝ) (X₀ V₀ : StageSpace→MovingInput) (y : ℝ)
    (XH : AnalyticAt ℝ X₀ (angularCenter zOriginalOrder y)) (VH : AnalyticAt ℝ V₀ (angularCenter zOriginalOrder y))
    (H : let a:=zInitialArgs X₀ V₀ y
      AnalyticCKJetAt r a.1 ∧ MeasuredLowerInitial p (zSourcePacked r) (fun q=>N q.1) a ∧
      AnalyticSpatialForcingAt (fun q : SourceArgs Unit=>g q.1) a ∧
      ∀ i,AnalyticAt ℝ (fun q : SourceArgs Unit=>c q.1 i) a) :
    ∃ A : MaterialAnalyticCauchyPatch (fun f q=>zNativeGood p r g N c X₀ V₀ f q ∧
      nativeRegisteredLowerGate zOriginalOrder (fun _ : Unit=>yStage) p (zSourcePacked r) N f q),A.y=y := by
  obtain ⟨hR,M,G,C⟩:=H
  have hj := actual_z_packed_argument_lower_jet_is_analytic r (zInitialArgs X₀ V₀ y) hR
  have A := (original_CK_actual_spatial_solved_joint_analytic p hj M.normal G C
    (cX:=fun _ _=>0) (fun _=>analyticAt_const) M.field M.mark M.decoder M.measured).1
  exact original_native_patch_from_measured_lower_data zOriginalOrder (fun _ : Unit=>yStage) p (zSourcePacked r) N
    (originalZStageFirstRhs p r g N c) X₀ V₀ y XH VH ⟨hj,M,A⟩

theorem original_actual_x_admissible_patch_from_measured_initial_rows
    (p : ChartParameters) (r : TX StageSpace→LowerCKJet) (g : TX StageSpace→SpatialStageForcing)
    (N : TX StageSpace→Tangent) (c : TX StageSpace→Fin 5→ℝ) (X₀ V₀ : StageSpace→MovingInput) (y : ℝ)
    (XH : AnalyticAt ℝ X₀ (angularCenter xOriginalOrder y)) (VH : AnalyticAt ℝ V₀ (angularCenter xOriginalOrder y))
    (H : let a:=xInitialArgs X₀ V₀ y
      AnalyticCKJetAt r a.1 ∧ MeasuredLowerInitial p (xSourcePacked r) (fun q=>N q.1) a ∧
      AnalyticSpatialForcingAt (fun q : SourceArgs (Fin 2)=>g q.1) a ∧
      ∀ i,AnalyticAt ℝ (fun q : SourceArgs (Fin 2)=>c q.1 i) a) :
    ∃ A : MaterialAnalyticCauchyPatch (fun f q=>xNativeGood p r g N c X₀ V₀ f q ∧
      nativeRegisteredLowerGate xOriginalOrder radialStages p (xSourcePacked r) N f q),A.y=y := by
  obtain ⟨hR,M,G,C⟩:=H
  have hj := actual_x_packed_argument_lower_jet_is_analytic r (xInitialArgs X₀ V₀ y) hR
  have A:=(original_CK_actual_spatial_solved_joint_analytic p hj M.normal G
    (cZ:=fun _ _=>0) (fun _=>analyticAt_const) C M.field M.mark M.decoder M.measured).2
  exact original_native_patch_from_measured_lower_data xOriginalOrder radialStages p (xSourcePacked r) N
    (originalXStageFirstRhs p r g N c) X₀ V₀ y XH VH ⟨hj,M,A⟩

#print axioms actual_early_completed_ranks_from_registered_gate
#print axioms original_native_patch_from_measured_lower_data
#print axioms original_actual_z_admissible_patch_from_measured_initial_rows
#print axioms original_actual_x_admissible_patch_from_measured_initial_rows
end
end SAQG.Sections.Gravity.MaterialExterior
