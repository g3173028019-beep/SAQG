import Gravity.MaterialLiteralQuietControlLift
import Gravity.MaterialLiteralRankPerturbations

/-! Identification of prescribed chart offsets with the manuscript's
physical native controls, at the literal lifted ring. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialTwelveRows
open SAQG.Quantum.MaterialPhaseBounds
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1300000

private theorem euler_equator_common (θ k b : ℝ) :
    EulerRight 0 θ (k*b) 0 (k*b)=b • Kz k θ := by
  simp [Kz,EulerRight,EulerCore,Ad,E_zero,smul_add,smul_smul,mul_comm]

private theorem euler_equator_latitude (θ : ℝ) : EulerRight 0 θ 0 1 0=t2 := by
  simp [EulerRight,EulerCore,Ad,E_zero]

private theorem euler_equator_phase (θ b : ℝ) :
    EulerRight 0 θ b 0 (-b)=b • phaseCurrent θ := by
  simp [phaseCurrent,EulerRight,EulerCore,Ad,E_zero,smul_add,smul_neg,neg_smul]

private theorem zeroBlockLiteral : (!![0,0,0;0,0,0;0,0,0]:M3)=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem euler_equator_phase_negative (θ b : ℝ) :
    EulerRight 0 θ (-b) 0 b=(-b) • phaseCurrent θ := by
  simpa only [neg_neg] using euler_equator_phase θ (-b)

private theorem ring_arcSource_zero (c : ChartParameters) (y : ℝ) :
    arcSource c (materialRingPoint y,0)=0 := by
  simp [arcSource,materialRingPoint,cx,cy,cz,ct,f,Z]

theorem literal_meridian_control_is_native (p : Reference) (η db df : ℝ)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0)) :
    let c := physicalQuietParams p η
    offsetTangentLinear c (materialRingPoint p.y,0) (meridianQuietOffset c db df)=
      quietNativeToActual η p.y p.θ (meridianVector p db df) := by
  dsimp only
  let c := physicalQuietParams p η
  rw [actual_quiet_equator_full_offset _ _ _ hF]
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [quietLaboratoryRate,ring_arcSource_zero,meridianQuietOffset,quietNativeToActual,
        meridianVector,boostedTime,boostedLong,materialRingPoint,cx,cy,cz,ct,arcSource,f,Z,physicalQuietParams] <;> ring
  · simp [offFromOffsets,off,meridianQuietOffset,quietNativeToActual,meridianVector,
      euler_equator_common,zeroBlockLiteral,c,physicalQuietParams]

theorem literal_latitude_control_is_native (p : Reference) (η : ℝ)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0)) :
    let c := physicalQuietParams p η
    offsetTangentLinear c (materialRingPoint p.y,0) (literalLatitudeOffsets 1)=
      quietNativeToActual η p.y p.θ (nativeNormalBasis p 5) := by
  dsimp only
  let c := physicalQuietParams p η
  rw [actual_quiet_equator_full_offset _ _ _ hF]
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [quietLaboratoryRate,ring_arcSource_zero,literalLatitudeOffsets,quietNativeToActual,
        nativeNormalBasis,boostedTime,boostedLong,materialRingPoint,cx,cy,c,physicalQuietParams]
  · simp [offFromOffsets,off,literalLatitudeOffsets,quietNativeToActual,nativeNormalBasis,
      euler_equator_latitude,zeroBlockLiteral,c,physicalQuietParams]

theorem literal_normalized_phase_control_is_native (p : Reference) (η : ℝ)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0)) :
    let c := physicalQuietParams p η
    offsetTangentLinear c (materialRingPoint p.y,0) (quietPhaseOffset c)=
      quietNativeToActual η p.y p.θ (phaseVector p) := by
  dsimp only
  let c := physicalQuietParams p η
  rw [actual_quiet_equator_full_offset _ _ _ hF]
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [quietLaboratoryRate,ring_arcSource_zero,quietPhaseOffset,quietNativeToActual,
        phaseVector,boostedTime,boostedLong,materialRingPoint,cx,cy,c,physicalQuietParams]
  · simp [offFromOffsets,off,quietPhaseOffset,quietNativeToActual,phaseVector,
      euler_equator_phase_negative,normalizedPhaseCurrent,zeroBlockLiteral,c,physicalQuietParams,
      Matrix.mul_smul,Matrix.smul_mul]

#print axioms literal_meridian_control_is_native
#print axioms literal_latitude_control_is_native
#print axioms literal_normalized_phase_control_is_native
end
end SAQG.Sections.Gravity.MaterialGramConnection
