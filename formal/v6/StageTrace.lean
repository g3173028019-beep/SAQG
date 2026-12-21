import StageCore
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

open ParameterCircle Metric
set_option synthInstance.maxSize 1024
def zData (ref : Reference) (n : ℕ) (x : JointTransverse) :=
  originalQuietZHarmonicCauchyRate ref n (x.1.2.2,x.2.1)
def zPos (x : JointTransverse) := quietRingValue x.1.2.2
def tData (p : ChartParameters) (X : JointLift→MovingInput) (V : JointTransverse→FieldOffsets)
    (x : JointTransverse) := freezeTemporalVelocity p X V x.2 x.1
abbrev StageOut (f : JointLift→MovingInput) (k : PreparationParameters) :=
  parameterFibre (priorNativeOnStage tOriginalOrder f) k

variable {ref : Reference} {n : ℕ}
  {Fz : ParameterStageRhs Unit} {Fx : ParameterStageRhs (Fin 2)} {Ft : ParameterStageRhs (Fin 3)}
  {X Z Y : JointLift→MovingInput} {v : JointTransverse→MovingInput} {V : JointTransverse→FieldOffsets}
  {Dz : StageInput zOriginalOrder (fun _=>yStage) Fz zPos (zData ref n)}
  {Dx : StageInput xOriginalOrder radialStages Fx (actualIncomingPosition xOriginalOrder Z) v}
  {Dt : StageInput tOriginalOrder temporalStages Ft (actualIncomingPosition tOriginalOrder X)
    (tData (physicalQuietParams ref ref.η) X V)}
  {rz rx rt : ℝ}

def FittedAt (ref : Reference) (n : ℕ) (k : PreparationParameters) (y : ℝ)
    (X : JointLift→MovingInput) (V : JointTransverse→FieldOffsets) (N : MaterialGramConnection.Tangent) (α c : ℝ) : Prop :=
  let p:=physicalQuietParams ref ref.η
  let b:=axis tOriginalOrder k y
  let J:=actualIncomingTemporalLaunchJet X measuredTemporalDirs b
  AnalyticAt ℝ V b ∧
  AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) J.point ∧
  (offsetDecodedMatrix p J.point).det≠0 ∧
  AnalyticAt ℝ (movingActualMark p) (J.point,J.spatialRate 2) ∧
  literalTemporalLaunchRows p J N (V b)=originalTemporalLaunchTarget n k.2.1 α 0 y c

theorem common_axis (σ : Equiv.Perm (Fin 3)) (k : PreparationParameters) (y : ℝ) :
    incomingParameterSlice σ (axis σ k y)=((0,k),y) :=
  (nativeParameterChart σ).symm_apply_eq.mpr rfl

theorem joined_stage_trace (hz : OnStage Dz rz Z) (hx : OnStage Dx rx X)
    (ht : OnStage Dt rt Y) (k : PreparationParameters) (kz : ‖k‖<rz) (kx : ‖k‖<rx)
    (kt : ‖k‖<rt) (y : ℝ) (N : MaterialGramConnection.Tangent) (α c : ℝ)
    (D : FittedAt ref n k y X V N α c) :
    physicalLaunchTrace ref n k y X Z V N α c (StageOut Y k) := by
  let p:=physicalQuietParams ref ref.η
  let x:=angularCenter tOriginalOrder y
  obtain ⟨_,zA,zT⟩:=hz.slice k kz y
  obtain ⟨_,_,xT⟩:=hx.slice k kx y
  obtain ⟨_,tA,tT⟩:=ht.slice k kt y
  have zP : AnalyticAt ℝ Z (incomingParameterSlice xOriginalOrder (axis xOriginalOrder k y)) := by
    have t:=(hz.slice k kz y).1
    rw [common_axis] at t ⊢
    exact t
  have xP : AnalyticAt ℝ X (incomingParameterSlice tOriginalOrder (axis tOriginalOrder k y)) := by
    have t:=(hx.slice k kx y).1
    rw [common_axis] at t ⊢
    exact t
  obtain ⟨vA,F,d,M,h⟩:=D
  have tV:=(original_native_frozen_position_and_velocity_analytic p X V x k xP vA F d).2
  have tC : ContinuousAt (fun a:StageSpace=>(a,k)) x := continuousAt_id.prodMk continuousAt_const
  have zC : ContinuousAt (fun u:ℝ=>axis zOriginalOrder k u) y :=
    ((nativeZPoint_deriv k y).continuousAt.snd)
  have tr:=tC.tendsto.eventually tT
  refine ⟨zA,?_,zT.self_of_nhds.2,xP,zP,xT.mono (fun _ h=>h.1),tV,
    AnalyticAt.comp (f:=fixedParameter k) tA (fixed_parameter_analytic k (0,x)),
    tr.mono (fun _ h=>h.1),?_,F,d,M,h⟩
  · exact (zC.tendsto.eventually zT).mono (fun _ hh=>hh.1)
  · have nn : ∀ᶠ u in 𝓝 x, AnalyticAt ℝ (priorNativeOnStage tOriginalOrder Y) (fixedParameter k (0,u)) := by
      exact (continuousAt_const.prodMk tC).tendsto.eventually tA.eventually_analyticAt
    filter_upwards [tr,nn] with u hu au
    exact (parameter_fibre_partial k evolutionAxis au.differentiableAt).trans hu.2
#print axioms joined_stage_trace
end
end SAQG.Sections.Gravity.MaterialExterior
