import ZActual
import CK.TemporalSpatialAxialInheritance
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

theorem z_actual_incoming (ref : Reference) (hp : SourceRange ref) (n : ℕ) (hn : n≠0) :
    ∃ r>0, ∀ (k : PreparationParameters), |k.1|<r → ∀ y∈Icc (0:ℝ) (2*Real.pi),
    ∀ (priorX priorZ : JointLift → MovingInput),
    let Z := priorNativeOnStage zOriginalOrder priorZ
    let X := priorNativeOnStage xOriginalOrder priorX
    let j := (angularCenter xOriginalOrder y,k)
    let b := (angularCenter tOriginalOrder y,k)
    AnalyticAt ℝ Z (nativeZPoint k y) →
    (Z ∘ nativeZPoint k) =ᶠ[𝓝 y] quietRingValue →
    readPartial Z evolutionAxis (nativeZPoint k y) = originalQuietZHarmonicCauchyRate ref n (y,k.1) →
    AnalyticAt ℝ priorX (incomingParameterSlice tOriginalOrder b) →
    AnalyticAt ℝ priorZ (incomingParameterSlice xOriginalOrder j) →
    (fun a => X (0,a)) =ᶠ[𝓝 j] actualIncomingPosition xOriginalOrder priorZ →
    IncomingSpatialAxialLaunch (physicalQuietParams ref ref.η)
      (actualIncomingTemporalLaunchJet priorX measuredTemporalDirs b) n k.1 y := by
  obtain ⟨r,hr,ok⟩ := original_quiet_z_harmonic_launch_uniform_fundamental ref hp n hn
  refine ⟨r,hr,?_⟩
  intro k hk y hy priorX priorZ Z X j b A T V ax az tr
  obtain ⟨U,D,E⟩ := actual_angular_readback_from_trace Z k y A T
  have rows := (ok y hy k.1 hk).2.2
  rw [original_z_launch_linear_rows_literal] at rows
  apply original_incoming_temporal_Z_reads_original_measured_spatial_launch
    (physicalQuietParams ref ref.η) priorX priorZ k n y ax az tr
  · change covectorP _ (Z (nativeZPoint k y),readPartial Z nativeZY (nativeZPoint k y))
      (readPartial Z evolutionAxis (nativeZPoint k y)) = _
    rw [U,D,V]
    exact congrFun rows 2
  · change localJetQ _ (actualHistoryAngularLower Z nativeZY evolutionAxis (nativeZPoint k y))
      (readPartial Z evolutionAxis (nativeZPoint k y)) = _
    unfold actualHistoryAngularLower localJetQ
    rw [U,D,E,V]
    exact congrFun rows 3
#print axioms z_actual_incoming
end
end SAQG.Sections.Gravity.MaterialExterior
