import JointTilt
import FitCircle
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



def tParam (e : ℝ) (τ : ℝ×ℝ) (z : JointSpace) : JointLift :=
  (nativeParameterChart tOriginalOrder).symm (z.2.1.1,z.2.1.2,actualRingTiltPreparation e τ z.1)

def tHistory (Y : JointLift→MovingInput) (e : ℝ) (τ : ℝ×ℝ) : JointSpace→MovingInput :=
  Y ∘ tParam e τ

theorem tParam_analytic (e : ℝ) (τ : ℝ×ℝ) (z : JointSpace) :
    AnalyticAt ℝ (tParam e τ) z := by
  have a : AnalyticAt ℝ (fun w:JointSpace=>w.2.1) z:=analyticAt_fst.comp analyticAt_snd
  exact ((nativeParameterChart tOriginalOrder).symm.analyticAt _).comp
    ((analyticAt_fst.comp a).prod ((analyticAt_snd.comp a).prod
      (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_const)))))

theorem tParam_deck (e : ℝ) (τ : ℝ×ℝ) (z : JointSpace) :
    tParam e τ (z+(0,angularPhysicalTranslation)) = ParameterCircle.deck (tParam e τ z) := by
  change ((WithLp.toLp 2 (fun i : Fin 3=> ![z.2.1.1+0,z.2.1.2.1+0,z.2.1.2.2.1+0] i),
    actualRingTiltPreparation e τ (z.1+0)), z.2.1.2.2.2+2*Real.pi) = _
  simp only [add_zero]
  rfl

theorem tParam_center (e : ℝ) (τ : ℝ×ℝ) (δ y : ℝ) :
    tParam e τ (jointCut (δ,y))=((0,actualRingTiltPreparation e τ δ),y) :=
  common_axis tOriginalOrder (actualRingTiltPreparation e τ δ) y

theorem stage_tilt_det (hp : SourceRange ref) (hn : n≠0)
    (hz : OnStage Dz rz Z) (hx : OnStage Dx rx X) (ht : OnStage Dt rt Y)
    {α β rf : ℝ} (fitted : FittedCircle ref n α β X V rf)
    (e : ℝ) (τ : ℝ×ℝ)
    (small : ‖actualRingTiltPreparation e τ 0‖<min rz (min rx (min rt rf)))
    (R : JointSpace→CorrectionBackgroundProfile) :
    ∀ᶠ δ in 𝓝[≠] (0:ℝ),∀ y∈initialAngularPeriod,
      actualMovingMarkAxialDet (physicalQuietParams ref ref.η) (tHistory Y e τ ∘ insertTilt δ)
        originalMaterialSpacetimeDirections (ringPoint y) = -(e*δ/(n:ℝ)) := by
  obtain ⟨r,hr,good⟩:=axial_at_ring_site hp hn
  have c : Continuous (actualRingTiltPreparation e τ) := by unfold actualRingTiltPreparation; fun_prop
  have sm := c.norm.continuousAt.eventually (gt_mem_nhds small)
  have sm' : ∀ᶠ δ : ℝ in 𝓝 0, |δ|<r :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [sm,sm'] with δ bound hd y hy
  rw [lt_min_iff,lt_min_iff,lt_min_iff] at bound
  let k:=actualRingTiltPreparation e τ δ
  have t:=joined_stage_trace hz hx ht k bound.1 bound.2.1 bound.2.2.1 y _ _ _ (fitted.2 k bound.2.2.2 y)
  exact good k hd y hy X Z V _ _ _ Y (R ∘ insertTilt δ) t
#print axioms stage_tilt_det
end
end SAQG.Sections.Gravity.MaterialExterior
