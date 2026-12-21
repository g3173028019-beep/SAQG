import SelectedTilt
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1500000
set_option autoImplicit false

open ParameterCircle Metric Moving9 Moving9.Site
open SAQG.Sections.Gravity.Smooth9.RingMask SAQG.Sections.Gravity.Hamilton09
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
open scoped ContDiff
set_option synthInstance.maxSize 1024

variable {ref : Reference} {n : ℕ}
  {Fz : ParameterStageRhs Unit} {Fx : ParameterStageRhs (Fin 2)} {Ft : ParameterStageRhs (Fin 3)}
  {X Z Y : JointLift→MovingInput} {v : JointTransverse→MovingInput} {V : JointTransverse→FieldOffsets}
  {Dz : StageInput zOriginalOrder (fun _=>yStage) Fz zPos (zData ref n)}
  {Dx : StageInput xOriginalOrder radialStages Fx (actualIncomingPosition xOriginalOrder Z) v}
  {Dt : StageInput tOriginalOrder temporalStages Ft (actualIncomingPosition tOriginalOrder X)
    (tData (physicalQuietParams ref ref.η) X V)}
  {rz rx rt : ℝ}




def jointSite (p : ChartParameters) (Y : JointLift→MovingInput) (e : ℝ) (τ : ℝ×ℝ)
    (R : JointSpace→CorrectionBackgroundProfile) : Site JointSpace :=
  ⟨p,tHistory Y e τ,R,jointDirections⟩

structure ZeroTilt (p : ChartParameters) (Y : JointLift→MovingInput)
    (e : ℝ) (τ : ℝ×ℝ) (R : JointSpace→CorrectionBackgroundProfile) : Prop where
  regular : ∀ y∈initialAngularPeriod,(jointSite p Y e τ R).BeforeAxialTilt (jointCut (0,y))
  normals : ∀ y∈initialAngularPeriod, ∀ᶠ q in 𝓝 (jointCut (0,y)), ContDiffAt ℝ ∞ R q ∧
    ∀ j,skewTraceless ((R q j).2)
  chart : ∀ y∈initialAngularPeriod, tHistory Y e τ (jointCut (0,y))∈exactAnalyticReferenceTarget p
  mark : ∀ y∈initialAngularPeriod,actualMovingMarkJet (tHistory Y e τ)
    (jointDirections 3) (jointCut (0,y))∈exactAnalyticReferenceMark p

theorem chosen_registered_tilt
 (hp : SourceRange ref) (hn : n≠0)
    (hz : OnStage Dz rz Z) (hx : OnStage Dx rx X) (ht : OnStage Dt rt Y)
    {α β rf : ℝ} (fitted : FittedCircle ref n α β X V rf)
    (e : ℝ) (τ : ℝ×ℝ)
    (small : ‖actualRingTiltPreparation e τ 0‖<min rz (min rx (min rt rf)))
    (R : JointSpace→CorrectionBackgroundProfile)

    (zero : ZeroTilt (physicalQuietParams ref ref.η) Y e τ R)
    (he : e≠0) {r : ℝ} (hr : 0<r) :
    ∃ δ : ℝ, 0 < |δ| ∧ |δ|<r ∧
      Ready (physicalQuietParams ref ref.η) (tHistory Y e τ ∘ insertTilt δ) (R ∘ insertTilt δ) := by
  let p := physicalQuietParams ref ref.η
  let W := tHistory Y e τ
  let U := {q:JointSpace | ‖(tParam e τ q).1‖<rt ∧ ContDiffAt ℝ ∞ R q ∧
    (∀ j,skewTraceless ((R q j).2)) ∧ W q∈exactAnalyticReferenceTarget p ∧
    actualMovingMarkJet W (jointDirections 3) q∈exactAnalyticReferenceMark p}
  have near : ∀ y∈initialAngularPeriod,jointCut (0,y)∈interior U := by
    intro y hy
    let z:=jointCut (0,y)
    have b : ‖(tParam e τ z).1‖<rt := by
      unfold z
      rw [tParam_center,Prod.norm_def]
      exact max_lt (by simpa using ht.1) (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp small).2).2).1
    have A := tParam_analytic e τ z
    have aw : AnalyticAt ℝ W z := (ht.2 _ b).1.comp A
    have j : AnalyticAt ℝ (actualMovingMarkJet W (jointDirections 3)) z :=
      aw.prod (((ContinuousLinearMap.apply ℝ MovingInput (jointDirections 3)).analyticAt _).comp aw.fderiv)
    apply mem_interior_iff_mem_nhds.mpr
    have B := A.continuousAt.fst.norm.eventually (gt_mem_nhds b)
    have T := aw.continuousAt.eventually ((exact_analytic_reference_target_open p).mem_nhds (zero.chart y hy))
    have M := j.continuousAt.eventually ((exact_analytic_reference_mark_open p).mem_nhds (zero.mark y hy))
    exact (B.and ((zero.normals y hy).and (T.and M))).mono
      (fun q h=>⟨h.1,h.2.1.1,h.2.1.2,h.2.2⟩)
  have a : ∀ q∈interior U,AnalyticAt ℝ W q :=
    fun q h=>(ht.2 _ (show q∈U from interior_subset h).1).1.comp (tParam_analytic e τ q)
  have d : ∀ q∈interior U,W (q+(0,angularPhysicalTranslation))=registeredDeck (W q) := by
    intro q h
    exact (congrArg Y (tParam_deck e τ q)).trans (ht.2 _ (show q∈U from interior_subset h).1).2.2
  exact select_tilt W R (interior U) isOpen_interior near a
    (fun q h=>(show q∈U from interior_subset h).2.1.contDiffWithinAt)
    (fun q h=>(show q∈U from interior_subset h).2.2.1) d
    (fun _ h=>(show _∈U from interior_subset h).2.2.2.1)
    (fun _ h=>(show _∈U from interior_subset h).2.2.2.2)
    zero.regular e n he hn (stage_tilt_det hp hn hz hx ht fitted e τ small R) hr
#print axioms chosen_registered_tilt
end
end SAQG.Sections.Gravity.MaterialExterior
