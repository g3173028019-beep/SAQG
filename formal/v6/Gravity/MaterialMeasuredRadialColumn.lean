import Gravity.MaterialMeasuredSpatialOrder
import Gravity.MaterialLiteralRadialRow

/-! Exact measured six-row radial meridian column of the actual field. -/
open Set Matrix
open scoped Matrix
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialTwelveRows (SourceRange meridianVector)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1150000

def actualPureMeridianRadial (y : ℝ) : Tangent :=
  (![0,0,0,Real.cos y,Real.sin y],0)

theorem actual_radial_column_is_native (p : Reference) (η : ℝ) :
    actualPureMeridianRadial p.y=quietNativeToActual η p.y p.θ (meridianVector p 1 0) := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [actualPureMeridianRadial,quietNativeToActual,meridianVector,boostedTime,boostedLong]
  · simp [actualPureMeridianRadial,quietNativeToActual,meridianVector]

private theorem radial_pair_is_projection (κ y : ℝ) (A : Tangent) :
    targetPair κ (actualPureMeridianRadial y) A=Real.cos y*A.1 3+Real.sin y*A.1 4 := by
  simp [targetPair,actualPureMeridianRadial,laboratoryPair,pair]

theorem measured_quiet_radial_column_exact
    (p : Reference) (R : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0)) :
    measuredQuietLoweredSpatial (physicalQuietParams p p.η) p.y (actualPureMeridianRadial p.y)=
      meridianColumn p 1 0 := by
  rw [meridianColumn_eq p 1 0 hp.dpos hp.radius]
  have H := fun t z x y et ez ex ey =>
    actual_radial_meridian_projection_hessian p p.η R t z x y et ez ex ey hp hR hT hF
  funext i
  unfold measuredQuietLoweredSpatial
  dsimp only at H ⊢
  rw [radial_pair_is_projection]
  fin_cases i <;>
    simp only [manuscriptSpatialPairOrder,quietNativeTangentDir,Matrix.cons_val_zero',Matrix.cons_val_succ',
      Fin.succ_mk,Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one]
  · rw [H 0 0 1 0 0 0 1 0]
    have hB := (equator_positive_radius p.S0 p.d hp.radius).ne'
    field_simp [hB] <;> ring
  · rw [H 0 0 0 1 0 0 0 1]
    ring
  · rw [H 0 0 1 0 0 0 0 1]
    ring
  · rw [H 0 1 0 0 0 0 0 1]
    ring
  · rw [H 0 1 0 0 0 1 0 0]
    ring
  · rw [H 0 1 0 0 0 0 1 0]
    ring

#print axioms actual_radial_column_is_native
#print axioms measured_quiet_radial_column_exact
end
end SAQG.Sections.Gravity.MaterialGramConnection

