import Gravity.MaterialMeasuredOffblockColumns
import Gravity.MaterialLiteralAzimuthalRow

/-! The physical relative slip E₁ is spatial-normal for the literal
ambient second form, in every one of the six measured rows. -/
open Set Matrix
open scoped Matrix
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialTwelveRows
open SAQG.Quantum.MaterialExtrinsic (transported)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1450000

private theorem native_slip_lowers_as_azimuth_off (p : Reference) (η : ℝ) (A : Tangent) :
    SAQG.Sections.Gravity.MaterialGramConnection.targetPair p.κ
      (quietNativeToActual η p.y p.θ (slipVector p)) A=
      (2/(B0 p))*((-Real.sin p.y)*A.1 3+Real.cos p.y*A.1 4)+
      SAQG.Sections.Gravity.MaterialGramConnection.targetPair p.κ
        (actualOffBlockColumn (physicalQuietParams p η) (transported (slipR p) p.y)) A := by
  unfold SAQG.Sections.Gravity.MaterialGramConnection.targetPair laboratoryPair
  simp [quietNativeToActual,boostedTime,boostedLong,slipVector,actualOffBlockColumn,physicalQuietParams]
  ring

theorem measured_actual_slip_spatial_rows_zero (p : Reference) (R : ℝ)
    (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ x∈Ioo (-R) R, 0<S p.S0 x^2-p.d^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0)) :
    measuredQuietLoweredSpatial (physicalQuietParams p p.η) p.y
      (quietNativeToActual p.η p.y p.θ (slipVector p))=0 := by
  have hs : Off (slipR p) := by
    intro i j h
    simp [slipR,A_off i j h]
  have hz := measured_offblock_column_exact p hp hF (slipR p) hs
  dsimp only at hz
  rw [actual_slip_compact_column_zero p hp] at hz
  have H := fun t z x y et ez ex ey =>
    actual_azimuthal_projection_hessian_zero p p.η R t z x y et ez ex ey hp hR hT hF
  funext i
  have hi := congrFun hz i
  unfold measuredQuietLoweredSpatial
  dsimp only at H hi ⊢
  rw [show (physicalQuietParams p p.η).κ=p.κ from rfl,native_slip_lowers_as_azimuth_off]
  simp only [Pi.zero_apply] at hi ⊢
  fin_cases i <;>
    simp only [manuscriptSpatialPairOrder,quietNativeTangentDir,Matrix.cons_val_zero',Matrix.cons_val_succ',
      Matrix.cons_val_succ,Fin.succ_mk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one] at hi ⊢
  · rw [H 0 0 1 0 0 0 1 0,mul_zero,zero_add]; exact hi
  · rw [H 0 0 0 1 0 0 0 1,mul_zero,zero_add]; exact hi
  · rw [H 0 0 1 0 0 0 0 1,mul_zero,zero_add]; exact hi
  · rw [H 0 1 0 0 0 0 0 1,mul_zero,zero_add]; exact hi
  · rw [H 0 1 0 0 0 1 0 0,mul_zero,zero_add]; exact hi
  · rw [H 0 1 0 0 0 0 1 0,mul_zero,zero_add]; exact hi

#print axioms measured_actual_slip_spatial_rows_zero
end
end SAQG.Sections.Gravity.MaterialGramConnection

