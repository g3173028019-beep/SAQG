import Gravity.MaterialLiteralWidthRow
import Gravity.MaterialLiteralTangentRows

/-! The actual six normal contractions in the manuscript’s row order
(xx,yy,xy,zy,zz,zx), and the complete literal width column. -/
open Set Matrix
open scoped Topology Matrix
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1150000

def manuscriptSpatialPairOrder : Fin 6→Fin 3×Fin 3 :=
  ![(1,1),(2,2),(1,2),(0,2),(0,0),(0,1)]

def measuredQuietLoweredSpatial (p : ChartParameters) (y : ℝ) (N : Tangent) (i : Fin 6) : ℝ :=
  let q : MovingInput := (materialRingPoint y,0)
  let j := (manuscriptSpatialPairOrder i).1
  let k := (manuscriptSpatialPairOrder i).2
  let u := quietNativeTangentDir j.succ
  let v := quietNativeTangentDir k.succ
  (-2:ℝ)*targetPair p.κ N (secondForm (movingLaboratory p) (movingU p) (movingInv p) u v q)

def actualWidthNormal : Tangent := (![0,1,0,0,0],0)

private theorem width_pair_is_component (κ : ℝ) (A : Tangent) :
    targetPair κ actualWidthNormal A=A.1 1 := by
  simp [targetPair,actualWidthNormal,laboratoryPair,pair]

theorem measured_quiet_width_column_exact
    (p : Reference) (R : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧ 0<1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0)) :
    measuredQuietLoweredSpatial (physicalQuietParams p p.η) p.y actualWidthNormal=widthColumn p := by
  have hw := fun i : Fin 6 => ((actual_width_normal_derivative 0).mul_const (widthRateProducts p i)).deriv
  have hW (i : Fin 6) : widthColumn p i=2*widthRateProducts p i := hw i
  have H := fun t z x y et ez ex ey =>
    actual_arc_normal_hessian p p.η R t z x y et ez ex ey hp hR hT hF
  funext i
  rw [hW]
  unfold measuredQuietLoweredSpatial
  dsimp only at H ⊢
  rw [width_pair_is_component]
  fin_cases i <;>
    simp only [manuscriptSpatialPairOrder,quietNativeTangentDir,Matrix.cons_val_zero',Matrix.cons_val_succ',
      Fin.succ_mk,Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one]
  · rw [H 0 0 1 0 0 0 1 0]
    simp [Matrix.cons_val_zero',Matrix.cons_val_succ',widthRateProducts,xWidth,pow_two] <;> ring
  · rw [H 0 0 0 1 0 0 0 1]
    simp [Matrix.cons_val_zero',Matrix.cons_val_succ',widthRateProducts]
  · rw [H 0 0 1 0 0 0 0 1]
    simp [Matrix.cons_val_zero',Matrix.cons_val_succ',widthRateProducts]
  · rw [H 0 1 0 0 0 0 0 1]
    simp [Matrix.cons_val_zero',Matrix.cons_val_succ',widthRateProducts]
  · rw [H 0 1 0 0 0 1 0 0]
    simp [Matrix.cons_val_zero',Matrix.cons_val_succ',widthRateProducts,bWidth,pow_two] <;> ring
  · rw [H 0 1 0 0 0 0 1 0]
    simp [Matrix.cons_val_zero',Matrix.cons_val_succ',widthRateProducts,bWidth,xWidth] <;> ring

#print axioms measured_quiet_width_column_exact
end
end SAQG.Sections.Gravity.MaterialGramConnection

