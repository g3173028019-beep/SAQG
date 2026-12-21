import Gravity.MaterialMeasuredSpatialOrder
import Gravity.MaterialLiteralLatitudeRow
import Gravity.MaterialLiteralPhaseNullRow
import Gravity.MaterialLiteralControlIdentities

/-! The actual meridian-height and latitude columns complete the genuine
six-row normal block. The normalized literal compact phase is annihilated
by the same measured rows. -/
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialTwelveRows (SourceRange meridianVector nativeNormalBasis phaseVector)
open SAQG.Quantum.MaterialPhaseBounds
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1600000

private theorem literal_f_shift_offset_is_meridian (c : ChartParameters) :
    literalFShiftOffsets c 1=meridianQuietOffset c 0 1 := by
  funext i
  fin_cases i <;> simp [literalFShiftOffsets,meridianQuietOffset,meridianFsRate,shearRate] <;> ring

theorem measured_quiet_delta_f_column_exact
    (p : Reference) (R : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧ 0≤1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0)) :
    measuredQuietLoweredSpatial (physicalQuietParams p p.η) p.y
      (quietNativeToActual p.η p.y p.θ (meridianVector p 0 1))=meridianColumn p 0 1 := by
  let c := physicalQuietParams p p.η
  have H := fun t z x y et ez ex ey =>
    actual_delta_f_lowered_spatial_reading p p.η R t z x y et ez ex ey hp hR hT hF
  rw [←literal_meridian_control_is_native p p.η 0 1 hF,←literal_f_shift_offset_is_meridian,
    meridianColumn_eq p 0 1 hp.dpos hp.radius]
  have hN : offsetDirection (literalFShiftOffsets c 1)=literalFShiftPoint c fShiftHeightDirection := rfl
  funext i
  change (-2:ℝ)*targetPair _ (targetVelocity _ _ _ (offsetDirection (literalFShiftOffsets c 1)) _)
      (secondForm _ _ _ _ _ _)=_
  rw [hN,show (physicalQuietParams p p.η).κ=p.κ from rfl]
  dsimp only [c]
  dsimp only at H
  fin_cases i <;>
    simp only [manuscriptSpatialPairOrder,quietNativeTangentDir,Matrix.cons_val_zero',Matrix.cons_val_succ',
      Matrix.cons_val_succ,Fin.succ_mk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one]
  · rw [H 0 0 1 0 0 0 1 0]; ring
  · rw [H 0 0 0 1 0 0 0 1]; ring
  · rw [H 0 0 1 0 0 0 0 1]; ring
  · rw [H 0 1 0 0 0 0 0 1]; ring
  · rw [H 0 1 0 0 0 1 0 0]; ring
  · rw [H 0 1 0 0 0 0 1 0]; ring

private theorem actual_latitude_reference_derivative (p : Reference) (i : Fin 6) :
    latitudeColumn p i=latScale p.κ p.k p.θ*latRateProducts p i := by
  exact ((actual_latitude_derivative p.κ p.k p.θ).mul_const (latRateProducts p i)).deriv

theorem measured_quiet_latitude_column_exact
    (p : Reference) (R : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧ 0≤1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0)) :
    measuredQuietLoweredSpatial (physicalQuietParams p p.η) p.y
      (quietNativeToActual p.η p.y p.θ (nativeNormalBasis p 5))=latitudeColumn p := by
  let c := physicalQuietParams p p.η
  have H := fun t z x y et ez ex ey =>
    actual_latitude_lowered_spatial_reading p p.η R t z x y et ez ex ey hp hR hT hF
  rw [←literal_latitude_control_is_native p p.η hF]
  have hN : offsetDirection (literalLatitudeOffsets 1)=latitudePoint c fShiftHeightDirection := rfl
  funext i
  rw [actual_latitude_reference_derivative]
  change (-2:ℝ)*targetPair _ (targetVelocity _ _ _ (offsetDirection (literalLatitudeOffsets 1)) _)
      (secondForm _ _ _ _ _ _)=_
  rw [hN,show (physicalQuietParams p p.η).κ=p.κ from rfl]
  dsimp only [c]
  dsimp only at H
  fin_cases i <;>
    simp only [manuscriptSpatialPairOrder,quietNativeTangentDir,Matrix.cons_val_zero',Matrix.cons_val_succ',
      Matrix.cons_val_succ,Fin.succ_mk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one]
  · rw [H 0 0 1 0 0 0 1 0]; simp [latRateProducts] <;> ring
  · rw [H 0 0 0 1 0 0 0 1]; simp [latRateProducts]
  · rw [H 0 0 1 0 0 0 0 1]; simp [latRateProducts]
  · rw [H 0 1 0 0 0 0 0 1]; simp [latRateProducts]
  · rw [H 0 1 0 0 0 1 0 0]; simp [latRateProducts]
  · rw [H 0 1 0 0 0 0 1 0]; simp [latRateProducts]

private theorem measured_pair_scale (κ s : ℝ) (U V : Tangent) :
    targetPair κ (s • U) V=s*targetPair κ U V := by
  unfold targetPair
  change laboratoryPair (s • U.1) V.1+pair κ (s • U.2) V.2=_
  rw [pair_smul_left]
  simp only [laboratoryPair,Pi.smul_apply,smul_eq_mul]
  ring

private theorem literal_normal_phase_offset (c : ChartParameters) :
    quietPhaseOffset c=(-(1/(c.d*phaseHeight c.κ c.θ)):ℝ) • literalPhaseOffsets 1 := by
  funext i
  fin_cases i <;> simp [quietPhaseOffset,literalPhaseOffsets]

theorem measured_actual_phase_spatial_rows_zero
    (p : Reference) (R : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧ 0≤1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0)) :
    measuredQuietLoweredSpatial (physicalQuietParams p p.η) p.y
      (quietNativeToActual p.η p.y p.θ (phaseVector p))=0 := by
  let c := physicalQuietParams p p.η
  have H := fun t z x y et ez ex ey =>
    actual_phase_lowered_spatial_reading_zero p p.η R t z x y et ez ex ey hp hR hT hF
  rw [←literal_normalized_phase_control_is_native p p.η hF,literal_normal_phase_offset,map_smul]
  have hN : offsetDirection (literalPhaseOffsets 1)=quietPhasePoint c fShiftHeightDirection := rfl
  funext i
  change (-2:ℝ)*targetPair _ (_ • targetVelocity _ _ _ (offsetDirection (literalPhaseOffsets 1)) _)
      (secondForm _ _ _ _ _ _)=0
  rw [hN,measured_pair_scale,show (physicalQuietParams p p.η).κ=p.κ from rfl]
  dsimp only [c]
  dsimp only at H
  fin_cases i <;>
    simp only [manuscriptSpatialPairOrder,quietNativeTangentDir,Matrix.cons_val_zero',Matrix.cons_val_succ',
      Matrix.cons_val_succ,Fin.succ_mk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one]
  all_goals rw [←mul_assoc,mul_comm (-2:ℝ),mul_assoc]
  · rw [H 0 0 1 0 0 0 1 0,mul_zero]
  · rw [H 0 0 0 1 0 0 0 1,mul_zero]
  · rw [H 0 0 1 0 0 0 0 1,mul_zero]
  · rw [H 0 1 0 0 0 0 0 1,mul_zero]
  · rw [H 0 1 0 0 0 1 0 0,mul_zero]
  · rw [H 0 1 0 0 0 0 1 0,mul_zero]

#print axioms measured_quiet_delta_f_column_exact
#print axioms measured_quiet_latitude_column_exact
#print axioms measured_actual_phase_spatial_rows_zero
end
end SAQG.Sections.Gravity.MaterialGramConnection
