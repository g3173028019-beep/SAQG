import Gravity.MaterialLiteralOffControlIdentities

/-! Genuine compensated third direction: its laboratory/compact
parts and its exact registered offset coincide with the source's E₃. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator ComplexConjugate Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialTwelveRows (B0 SourceRange meridianVector phaseVector)
open SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialExtrinsic (actual_off_skew_traceless transported)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1500000

theorem literal_native_frame_add (η y θ : ℝ) (U V : SAQG.Quantum.MaterialTwelveRows.Vector) :
    quietNativeToActual η y θ (addV U V)=quietNativeToActual η y θ U+quietNativeToActual η y θ V := by
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [quietNativeToActual,addV,boostedTime,boostedLong] <;> ring
  · simp [quietNativeToActual,addV,Matrix.mul_add,Matrix.add_mul]

theorem literal_native_frame_smul (η y θ a : ℝ) (V : SAQG.Quantum.MaterialTwelveRows.Vector) :
    quietNativeToActual η y θ (smulV a V)=a • quietNativeToActual η y θ V := by
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [quietNativeToActual,smulV,boostedTime,boostedLong] <;> ring
  · simp [quietNativeToActual,smulV,Matrix.mul_smul,Matrix.smul_mul]

private theorem physical_R0_skew (p : Reference) : (R0 p)ᴴ = -R0 p := by
  have hs (r : ℝ) (X : M3) (h : Xᴴ = -X) : (r • X)ᴴ = -(r • X) := by
    rw [real_smul_matrix,Matrix.conjTranspose_smul,h]
    simp [Complex.star_def,smul_neg]
  unfold R0 rawR0
  apply hs
  have hW : (W p.y)ᴴ = -W p.y := (actual_off_skew_traceless _ _).1
  have hZ : (Zaxis p.y)ᴴ = -Zaxis p.y := (actual_off_skew_traceless _ _).1
  rw [Matrix.conjTranspose_sub,hs _ _ hW,hs _ _ hZ]
  abel

theorem actual_base_R0_off (p : Reference) : Off (baseR0 p) := by
  unfold baseR0 untransport Ad
  rw [t3,E_diagonal,E_diagonal]
  intro i j h
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal,actual_R0_off p i j h]

theorem literal_compensated_third_control_is_native (p : Reference) (η : ℝ)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0)) :
    let c := physicalQuietParams p η
    offsetTangentLinear c (materialRingPoint p.y,0) (quietE3Offset c (originA p) (R0 p))=
      quietNativeToActual η p.y p.θ (E3 p) := by
  dsimp only
  have hm := literal_meridian_control_is_native p η (compensatingB p) (compensatingf p) hF
  have hr := literal_offblock_control_is_native p η (R0 p) (actual_R0_off p) (physical_R0_skew p) hF
  have hφ := literal_normalized_phase_control_is_native p η hF
  dsimp only at hm hr hφ
  let c := physicalQuietParams p η
  change offsetTangentLinear c (materialRingPoint p.y,0)
    ((meridianQuietOffset c (compensatingB p) (compensatingf p)+offQuietOffset (R0 p))-
      H0Q p • quietPhaseOffset c)=
      quietNativeToActual η p.y p.θ
        (addV (addV (meridianVector p (compensatingB p) (compensatingf p)) ⟨0,0,0,0,0,R0 p⟩)
          (smulV (-H0Q p) (phaseVector p)))
  rw [map_sub,map_add,map_smul,hm,hr,hφ,literal_native_frame_add,literal_native_frame_add,
    literal_native_frame_smul,neg_smul,sub_eq_add_neg]

#print axioms actual_base_R0_off
#print axioms literal_compensated_third_control_is_native
end
end SAQG.Sections.Gravity.MaterialGramConnection
