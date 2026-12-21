import ZTransfer
import CK.TemporalTiltRawReadback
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

variable (ref : Reference) (n : ℕ)
def physicalLaunchTrace (k : PreparationParameters) (y : ℝ)
    (priorX priorZ : JointLift → MovingInput) (V : JointTransverse→FieldOffsets)
    (N : MaterialGramConnection.Tangent) (α c : ℝ) (Y : TX StageSpace→MovingInput) : Prop :=
  let p := physicalQuietParams ref ref.η
  let Z := priorNativeOnStage zOriginalOrder priorZ
  let X := priorNativeOnStage xOriginalOrder priorX
  let j := (angularCenter xOriginalOrder y,k)
  let x := angularCenter tOriginalOrder y
  let b := (x,k)
  let J := actualIncomingTemporalLaunchJet priorX measuredTemporalDirs b
  AnalyticAt ℝ Z (nativeZPoint k y) ∧
  (Z ∘ nativeZPoint k) =ᶠ[𝓝 y] quietRingValue ∧
  readPartial Z evolutionAxis (nativeZPoint k y) = originalQuietZHarmonicCauchyRate ref n (y,k.1) ∧
  AnalyticAt ℝ priorX (incomingParameterSlice tOriginalOrder b) ∧
  AnalyticAt ℝ priorZ (incomingParameterSlice xOriginalOrder j) ∧
  (fun a => X (0,a)) =ᶠ[𝓝 j] actualIncomingPosition xOriginalOrder priorZ ∧
  AnalyticAt ℝ (freezeTemporalVelocity p priorX V k) x ∧
  AnalyticAt ℝ Y (0,x) ∧
  (fun z=>Y (0,z))=ᶠ[𝓝 x] freezeTemporalPosition priorX k ∧
  (fun z=>readPartial Y evolutionAxis (0,z))=ᶠ[𝓝 x] freezeTemporalVelocity p priorX V k ∧
  AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) J.point ∧
  (offsetDecodedMatrix p J.point).det≠0 ∧
  AnalyticAt ℝ (movingActualMark p) (J.point,J.spatialRate 2) ∧
  literalTemporalLaunchRows p J N (V b)=originalTemporalLaunchTarget n k.2.1 α 0 y c

theorem physical_launch_to_axial_det (hp : SourceRange ref) (hn : n≠0) :
    ∃ r>0, ∀ (k : PreparationParameters), |k.1|<r → ∀ y∈Icc (0:ℝ) (2*Real.pi),
      ∀ X Z V N α c Y, physicalLaunchTrace ref n k y X Z V N α c Y →
      actualMovingMarkAxialDet (physicalQuietParams ref ref.η) Y nativeTemporalAxialFrame
        (0,angularCenter tOriginalOrder y) = -(k.2.1*k.1/(n:ℝ)) := by
  obtain ⟨r,hr,ok⟩ := z_actual_incoming ref hp n hn
  refine ⟨r,hr,?_⟩
  intro k hk y hy X Z V N α c Y H
  rcases H with ⟨a,b,d,e,f,g,h,i,j,l,q,t,u,v⟩
  exact (original_controlled_temporal_actual_axial_det_with_spatial_launch
    (physicalQuietParams ref ref.η) X V N k n hn α c y Y e h i j l q t u v
    (ok k hk y hy X Z a b d e f g)).1

#print axioms physical_launch_to_axial_det
end
end SAQG.Sections.Gravity.MaterialExterior
