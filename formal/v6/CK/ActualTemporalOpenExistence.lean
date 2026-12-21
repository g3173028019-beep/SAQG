import CK.ActualPackedAnalytic
import Gravity.MaterialCKReferenceOpenGate
/-! The native time solution is constructed on a two-sided measured
rank and decoded physical chart neighborhood, not on the larger class
of analytic but possibly inadmissible lower states. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialGramProjection
open Filter Set Metric Matrix
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1024

theorem actual_registered_temporal_rank_from_literal_matrix
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (A : DeckLowerAdmissibility p j) (H : (analyticCKMatrix p j N).det≠0) :
    (analyticCKMatrix p (registeredCKLowerJet j) (physicalDeckTangent N)).det≠0 := by
  let M:=analyticCKMatrix p j N
  let D:=analyticCKMatrix p (registeredCKLowerJet j) (physicalDeckTangent N)
  have R (v : FieldOffsets) : D *ᵥ originalRegisteredOffsetTwist v=M *ᵥ v := by
    have h:=original_actual_CK_measured_matrix_deck p j N v A
    rw [←LinearMap.toMatrix'_mulVec,←LinearMap.toMatrix'_mulVec,
      actual_CK_matrix_represents_readout,actual_CK_matrix_represents_readout] at h
    exact h
  have mInj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr H))
  have dInj : Function.Injective D.mulVec := by
    intro a b eq
    have J : M *ᵥ originalRegisteredOffsetTwist a=M *ᵥ originalRegisteredOffsetTwist b := by
      rw [←R,←R,original_registered_offset_twist_involutive,original_registered_offset_twist_involutive]
      exact eq
    simpa only [original_registered_offset_twist_involutive] using
      congrArg originalRegisteredOffsetTwist (mInj J)
  exact isUnit_iff_ne_zero.mp (D.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp dInj))

def physicalTemporalGate (p : ChartParameters) (j : LowerCKJet) (N : Tangent) : Prop :=
  DeckLowerAdmissibility p j ∧ ActualConnectionDeckNeighborhood p (j.point,j.sRate) ∧
    (analyticCKMatrix p j N).det≠0 ∧
    (analyticCKMatrix p (registeredCKLowerJet j) (physicalDeckTangent N)).det≠0

theorem physical_registered_stage_admissibility_is_a_neighborhood
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {a : D}
    (p : ChartParameters) {j : D→LowerCKJet} {N : D→Tangent}
    (hj : AnalyticCKJetAt j a) (hN : AnalyticTangent N a)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j a).point)
    (hFd : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (registeredDeck (j a).point))
    (hM : AnalyticAt ℝ (movingActualMark p) ((j a).point,(j a).spatialRate 2))
    (hMd : AnalyticAt ℝ (movingActualMark p) (markDeckPoint ((j a).point,(j a).spatialRate 2)))
    (hD : (offsetDecodedMatrix p (j a).point).det≠0)
    (hDd : (offsetDecodedMatrix p (registeredDeck (j a).point)).det≠0)
    (hR : (analyticCKMatrix p (j a) (N a)).det≠0) :
    ∀ᶠ q in 𝓝 a,DeckLowerAdmissibility p (j q) ∧
      (∀ v : MovingInput,ActualConnectionDeckNeighborhood p ((j q).point,v)) ∧
      (analyticCKMatrix p (j q) (N q)).det≠0 ∧
      (analyticCKMatrix p (registeredCKLowerJet (j q)) (physicalDeckTangent (N q))).det≠0 := by
  let j₀:=j a
  have C : ContinuousAt (fun q=>registeredDeck (j q).point) a :=
    (AnalyticAt.comp (f:=fun q=> (j q).point) (g:=registeredDeck) (native_registered_deck_analytic j₀.point) hj.point).continuousAt
  let m := fun q=>( (j q).point,(j q).spatialRate 2)
  have MC : AnalyticAt ℝ m a := hj.point.prod (hj.space 2)
  have MCD : AnalyticAt ℝ (fun q=>markDeckPoint (m q)) a := by
    unfold markDeckPoint
    exact ((native_registered_deck_analytic _).comp hj.point).prod
      ((literalDeckRateCLM.analyticAt _).comp (hj.space 2))
  filter_upwards [hj.point.continuousAt.tendsto.eventually hF.eventually,
    C.tendsto.eventually hFd.eventually,MC.continuousAt.tendsto.eventually hM.eventually_analyticAt,
    MCD.continuousAt.tendsto.eventually hMd.eventually_analyticAt,
    hj.point.continuousAt.tendsto.eventually (actual_decoded_matrix_unit_near p _ hF hD),
    C.tendsto.eventually (actual_decoded_matrix_unit_near p _ hFd hDd),
    original_actual_three_registered_stage_ranks_persist_near p hj hN hF hM hR]
    with q f fd m md d dd rank
  obtain ⟨A,Cn⟩:=original_actual_three_stages_local_deck_admissibility p (j q) f fd m md d dd
  exact ⟨A,Cn,rank.1,actual_registered_temporal_rank_from_literal_matrix p (j q) (N q) A rank.1⟩

def temporalStateAdmissible (p : ChartParameters) (N : TX StageSpace→Tangent)
    (s : GateState MovingInput (Fin 3)) : Prop :=
  physicalTemporalGate p (temporalArgsLower (readArgs temporalStages s)) (N s.1)

private theorem actual_packed_temporal_state_eq (X : TX StageSpace→MovingInput) (q : TX StageSpace)
    (H : AnalyticAt ℝ X q) :
    temporalArgsLower (readArgs temporalStages (state (physExt temporalStages X) q)) =
    actualTemporalLowerJet temporalStages X q := by
  let V:=readPartial X evolutionAxis
  let W:=fun i=>readPartial X (transverseAxis (temporalStages i))
  have J : fderiv ℝ (physExt temporalStages X) q =
      (fderiv ℝ X q).prod ((fderiv ℝ V q).prod (fderiv ℝ (fun z=>fun i=>W i z) q)) := by
    exact (H.differentiableAt.hasFDerivAt.prodMk
      ((original_ck_partial_analytic H evolutionAxis).differentiableAt.hasFDerivAt.prodMk
      (AnalyticAt.pi (fun i=>original_ck_partial_analytic H (transverseAxis (temporalStages i)))).differentiableAt.hasFDerivAt)).fderiv
  have JA (d : TX StageSpace) (i : Fin 3) :
      fderiv ℝ (fun z=>fun i=>W i z) q d i=readPartial (W i) d q := by
    have A := (AnalyticAt.pi (fun i=>original_ck_partial_analytic H (transverseAxis (temporalStages i)))).differentiableAt
    have B := ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>MovingInput) i).hasFDerivAt.comp q A.hasFDerivAt).fderiv
    exact (congrArg (fun L : TX StageSpace→L[ℝ]MovingInput=>L d) B).symm
  have S (i : Fin 3) : spaceDeriv (physExt temporalStages X) q (temporalStages i)=
      (readPartial X (transverseAxis (temporalStages i)) q,
       readPartial V (transverseAxis (temporalStages i)) q,fun k=>readPartial (W k) (transverseAxis (temporalStages i)) q) := by
    change fderiv ℝ (physExt temporalStages X) q (0,temporalStages i)=_
    rw [J]
    exact Prod.ext rfl (Prod.ext rfl (funext (JA (0,temporalStages i))))
  unfold temporalArgsLower readArgs state actualTemporalLowerJet
  dsimp only
  simp_rw [S]
  rfl

def TemporalMeasuredInitial (p : ChartParameters) (g : TX StageSpace→CKForcing) (N : TX StageSpace→Tangent)
    (X₀ V₀ : StageSpace→MovingInput) (y : ℝ) : Prop :=
  let a:=tInitialArgs X₀ V₀ y
  let j:=temporalArgsLower (P:=StageSpace)
  AnalyticTangent (fun q : SourceArgs (Fin 3)=>N q.1) a ∧
      AnalyticCKForcingAt (fun q : SourceArgs (Fin 3)=>g q.1) a ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j a).point ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (registeredDeck (j a).point) ∧
      AnalyticAt ℝ (movingActualMark p) ((j a).point,(j a).spatialRate 2) ∧
      AnalyticAt ℝ (movingActualMark p) (markDeckPoint ((j a).point,(j a).spatialRate 2)) ∧
      (offsetDecodedMatrix p (j a).point).det≠0 ∧ (offsetDecodedMatrix p (registeredDeck (j a).point)).det≠0 ∧
      (analyticCKMatrix p (j a) (N a.1)).det≠0

theorem original_actual_temporal_admissible_patch_from_measured_initial_rows
    (p : ChartParameters) (g : TX StageSpace→CKForcing) (N : TX StageSpace→Tangent)
    (X₀ V₀ : StageSpace→MovingInput) (y : ℝ)
    (XH : AnalyticAt ℝ X₀ (angularCenter tOriginalOrder y)) (VH : AnalyticAt ℝ V₀ (angularCenter tOriginalOrder y))
    (h : TemporalMeasuredInitial p g N X₀ V₀ y) :
    ∃ A : MaterialAnalyticCauchyPatch (fun f q=>tNativeGood p g N X₀ V₀ f q ∧ temporalNativeAdmissible p N f q),A.y=y := by
  let a:=tInitialArgs X₀ V₀ y
  let s:=initialStageState temporalStages X₀ V₀ (angularCenter tOriginalOrder y)
  let U : Set (GateState MovingInput (Fin 3)) := {w|temporalStateAdmissible p N w}
  unfold TemporalMeasuredInitial at h
  dsimp only at h
  obtain ⟨hN,hg,hF,hFd,hM,hMd,hD,hDd,hR⟩:=h
  have hj := actual_temporal_argument_lower_jet_is_analytic a
  have F := original_CK_actual_temporal_solved_joint_analytic p hj hg hN hF hM hD hR
  have K : ∀ᶠ q : SourceArgs (Fin 3) in 𝓝 a,
      physicalTemporalGate p (temporalArgsLower q) (N q.1) :=
    by
      have E := physical_registered_stage_admissibility_is_a_neighborhood p hj hN hF hFd hM hMd hD hDd hR
      refine E.mono ?_
      intro q h
      exact ⟨h.1,h.2.1 (temporalArgsLower q).sRate,h.2.2⟩
  have Hread := rhs_arguments_analytic (P:=StageSpace) (E:=MovingInput) (I:=Fin 3) temporalStages s
  have L : ∀ᶠ q in 𝓝 s,temporalStateAdmissible p N q :=
    Hread.continuousAt.tendsto.eventually K
  have I : s∈interior U:=mem_interior_iff_mem_nhds.mpr L
  obtain ⟨A,E⟩:=original_native_patch_from_analytic_initial_germ tOriginalOrder temporalStages
    (actualTemporalCkRhs p g N) X₀ V₀ y (interior U) isOpen_interior XH VH F I
  refine ⟨⟨A.r,A.y,A.hr,A.solve,A.ana,?_⟩,E⟩
  intro q hq
  refine ⟨(A.good q hq).1,?_⟩
  let C:=nativeStageChart tOriginalOrder
  let X:=A.solve ∘ C.symm
  have AX : AnalyticAt ℝ X (C q) :=
    AnalyticAt.comp (f:=⇑C.symm) (g:=A.solve) ((C.symm_apply_apply q).symm ▸ A.ana q hq) (C.symm.analyticAt _)
  have B : temporalStateAdmissible p N (state (physExt temporalStages X) (C q)) :=
    interior_subset (A.good q hq).2
  change physicalTemporalGate p (actualTemporalLowerJet temporalStages X (C q)) (N (C q))
  unfold temporalStateAdmissible at B
  rw [actual_packed_temporal_state_eq X (C q) AX] at B
  exact B

#print axioms actual_registered_temporal_rank_from_literal_matrix
#print axioms physical_registered_stage_admissibility_is_a_neighborhood
#print axioms original_actual_temporal_admissible_patch_from_measured_initial_rows
end
end SAQG.Sections.Gravity.MaterialExterior
