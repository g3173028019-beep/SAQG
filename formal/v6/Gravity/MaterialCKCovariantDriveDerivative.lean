import Gravity.MaterialCKActualTemporalDriveResponse
import Gravity.MaterialCKScaledResponseAnalysis

/-! Native offset coefficients of the source moving response:
differentiate the actual measured inverse, with its actual constant
harmonic readout, and keep its uniform local order against ε². -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialGramProjection
open Filter Matrix Asymptotics
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 700000
attribute [local irreducible] analyticCKMatrix actualChosenSeedOffsets quietPhysicalSeed
  movingLaboratory movingU movingInv movingActualMark solvedCovariantCK

def actualUnitDriveReadout (c : ChartParameters) (p : Reference) (n : ℕ) (ζ y : ℝ) : Fin 13→ℝ :=
  (2*ζ) • (Real.sin (n*y) • quietSeedSelectedRhs c.κ p 0 y -
    ((n:ℝ)*Real.cos (n*y)) • quietSeedSelectedRhs c.κ p 1 y)

theorem original_covariant_drive_reads_exact_native_inverse_unit
    (c : ChartParameters) (p : Reference) (j : LowerCKJet)
    (n : ℕ) (ε ζ y : ℝ) :
    actualHarmonicDriveOffsets c p j n ε ζ y =
      ε • ((analyticCKMatrix c j (quietPhysicalSeed p 2 y))⁻¹ *ᵥ actualUnitDriveReadout c p n ζ y) := by
  unfold actualHarmonicDriveOffsets actualChosenSeedOffsets actualUnitDriveReadout
  rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul]
  rw [show ε*(2*ζ) = 2*ε*ζ by ring]

theorem original_actual_covariant_moving_drive_derivative_and_quadratic
    (c : ChartParameters) (p : Reference) {j : ℝ→LowerCKJet}
    (g : ℝ→CKForcing) (n : ℕ) (ζ y : ℝ) (hj : AnalyticCKJetAt j 0)
    (hF : AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) (j 0).point)
    (hM : AnalyticAt ℝ (movingActualMark c) ((j 0).point,(j 0).spatialRate 2))
    (hd : (analyticCKMatrix c (j 0) (quietPhysicalSeed p 2 y)).det ≠ 0) :
    let Δ := fun ε => solvedCovariantCK c (j ε) (sourceTemporalHarmonicForcing c p n ε ζ y (g ε))
        (quietPhysicalSeed p 2 y) - solvedCovariantCK c (j ε) (g ε) (quietPhysicalSeed p 2 y)
    let A := fun ε => ((analyticCKMatrix c (j ε) (quietPhysicalSeed p 2 y))⁻¹ *ᵥ
      actualUnitDriveReadout c p n ζ y)
    HasDerivAt Δ (A 0) 0 ∧ (fun ε => Δ ε-ε • A 0) =O[𝓝 (0:ℝ)] (fun ε=>ε^2) := by
  let M := fun ε=>analyticCKMatrix c (j ε) (quietPhysicalSeed p 2 y)
  let v := actualUnitDriveReadout c p n ζ y
  have hN : AnalyticTangent (fun _ : ℝ=>quietPhysicalSeed p 2 y) 0 :=
    ⟨fun _=>analyticAt_const,analyticAt_const⟩
  have hA : AnalyticRows M 0 := original_CK_actual_common_rows_joint_analytic c hj hN hF hM
  have hx : AnalyticAt ℝ (fun ε => (M ε)⁻¹ *ᵥ v) 0 :=
    finite_analytic_mulvec_solve hA hd (R:=fun _=>v) (fun _=>analyticAt_const)
  apply scaled_response_derivative_and_quadratic hx.differentiableAt
  filter_upwards [hA.det.continuousAt.eventually_ne hd] with ε hε
  rw [original_actual_temporal_harmonic_covariant_response c p (j ε) (g ε) n ε ζ y hε,
    original_covariant_drive_reads_exact_native_inverse_unit]

#print axioms original_covariant_drive_reads_exact_native_inverse_unit
#print axioms original_actual_covariant_moving_drive_derivative_and_quadratic
end
end SAQG.Sections.Gravity.MaterialGramConnection
