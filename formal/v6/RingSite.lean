import StageTrace
import Gravity.Section09HamiltonSameTiltReference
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

open ParameterCircle Metric Moving9
set_option synthInstance.maxSize 1024
variable {ref : Reference} {n : ℕ}
  {Fz : ParameterStageRhs Unit} {Fx : ParameterStageRhs (Fin 2)} {Ft : ParameterStageRhs (Fin 3)}
  {X Z Y : JointLift→MovingInput} {v : JointTransverse→MovingInput} {V : JointTransverse→FieldOffsets}
  {Dz : StageInput zOriginalOrder (fun _=>yStage) Fz zPos (zData ref n)}
  {Dx : StageInput xOriginalOrder radialStages Fx (actualIncomingPosition xOriginalOrder Z) v}
  {Dt : StageInput tOriginalOrder temporalStages Ft (actualIncomingPosition tOriginalOrder X)
    (tData (physicalQuietParams ref ref.η) X V)}
  {rz rx rt : ℝ}


def ringPoint (y : ℝ) : MovingInput := ((0,0,0,y),0)
def ringSite (p : ChartParameters) (Y : JointLift→MovingInput) (k : PreparationParameters)
    (R : MovingInput→CorrectionBackgroundProfile) : Site MovingInput :=
  ⟨p, fun z=>StageOut Y k z.1,R,originalMaterialSpacetimeDirections⟩

theorem axial_at_ring_site (hp : SourceRange ref) (hn : n≠0) :
    ∃ r>0, ∀ (k : PreparationParameters), |k.1|<r → ∀ y∈Icc (0:ℝ) (2*Real.pi),
      ∀ X Z V N α c (Y : JointLift→MovingInput) R, physicalLaunchTrace ref n k y X Z V N α c (StageOut Y k) →
      (ringSite (physicalQuietParams ref ref.η) Y k R).axial (ringPoint y) = -(k.2.1*k.1/(n:ℝ)) := by
  obtain ⟨r,hr,h⟩:=physical_launch_to_axial_det ref n hp hn
  refine ⟨r,hr,?_⟩
  intro k hk y hy X Z V N α c Y R D
  have det:=h k hk y hy X Z V N α c (StageOut Y k) D
  rcases D with ⟨_,_,_,hp,_,_,hv,ha,hX,hV,_,_,hm,_⟩
  let p:=physicalQuietParams ref ref.η
  let x:=angularCenter tOriginalOrder y
  let J:=actualIncomingTemporalLaunchJet X measuredTemporalDirs (x,k)
  let A₀:=freezeTemporalPosition X k
  let v₀:=freezeTemporalVelocity p X V k
  let a:TX StageSpace:=(0,x)
  obtain ⟨m,J₀⟩ := original_frozen_temporal_lower_reads_exact_splice p X V y k hp hv
  have cut := original_temporal_native_trace_determines_lower_jet (StageOut Y k) A₀ v₀ y ha hX hV
  have E : actualTemporalLowerJet temporalStages (StageOut Y k) a=
      temporalNativeSwapLower {J with sRate:=v₀ x,mixedSecond:=m} := cut.trans J₀
  have at2 : temporalNativeTangentialSwap 2=2 := rfl
  have ep : (actualTemporalLowerJet temporalStages (StageOut Y k) a).point=J.point := by
    have B:=congrArg LowerCKJet.point E
    simpa only [temporalNativeSwapLower] using B
  have ey : (actualTemporalLowerJet temporalStages (StageOut Y k) a).spatialRate 2=J.spatialRate 2 := by
    have B:=congrArg (fun j : LowerCKJet=>j.spatialRate 2) E
    simpa only [temporalNativeSwapLower,at2] using B
  apply Eq.trans (original_temporal_axial_det_in_physical_Hamilton_carrier p (StageOut Y k) a ha ?_) det
  rw [ep,ey]
  exact hm
#print axioms axial_at_ring_site
end
end SAQG.Sections.Gravity.MaterialExterior
