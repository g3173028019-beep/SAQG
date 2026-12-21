import Gravity.MaterialMeasuredBlockColumns
import Gravity.MaterialMeasuredRadialColumn
import Gravity.MaterialMeasuredOffblockColumns

/-! The actual covariant six spatial rows on the physical native normal
basis: equality to the exact source table and a strict real determinant. -/
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialTwelveRows (SourceRange nativeNormalBasis meridianVector)
open SAQG.Quantum.MaterialExtrinsic (testC testZ transported)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1700000

theorem measured_native_six_spatial_block
    (p : Reference) (R : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ x∈Ioo (-R) R, 0<S p.S0 x^2-p.d^2 ∧ 0<1-(B₁ p.S0 p.d x)^2-(f₁ p.S0 p.d x)^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0))
    (i j : Fin 6) :
    measuredQuietLoweredSpatial (physicalQuietParams p p.η) p.y
      (quietNativeToActual p.η p.y p.θ (nativeNormalBasis p j)) i=actualResponse p i j := by
  have δB := measured_quiet_radial_column_exact p R hp hR (fun x hx => (hT x hx).1) hF
  rw [actual_radial_column_is_native p p.η] at δB
  have hT' : ∀ x∈Ioo (-R) R, 0<S p.S0 x^2-p.d^2 ∧
      0≤1-(B₁ p.S0 p.d x)^2-(f₁ p.S0 p.d x)^2 :=
    fun x hx => ⟨(hT x hx).1,(hT x hx).2.le⟩
  have δf := measured_quiet_delta_f_column_exact p R hp hR hT' hF
  have Hθ := measured_quiet_latitude_column_exact p R hp hR hT' hF
  have W := measured_quiet_width_column_exact p R hp hR hT hF
  have C := measured_offblock_column_exact p hp hF testC (test_Rc_off _ _)
  have Z := measured_offblock_column_exact p hp hF testZ (test_Rz_off _ _)
  dsimp only at C Z
  have hOff (X : M3) :
      quietNativeToActual p.η p.y p.θ (⟨0,0,0,0,0,X⟩:SAQG.Quantum.MaterialTwelveRows.Vector)=
        actualOffBlockColumn (physicalQuietParams p p.η) X := by
    apply Prod.ext
    · funext k
      fin_cases k <;> simp [quietNativeToActual,actualOffBlockColumn,boostedTime,boostedLong]
    · rfl
  have hWidth : quietNativeToActual p.η p.y p.θ (nativeNormalBasis p 4)=actualWidthNormal := by
    apply Prod.ext
    · funext k
      fin_cases k <;> simp [quietNativeToActual,nativeNormalBasis,actualWidthNormal,boostedTime,boostedLong]
    · simp [quietNativeToActual,nativeNormalBasis,actualWidthNormal]
  fin_cases j
  · exact congrFun δB i
  · exact congrFun δf i
  · change measuredQuietLoweredSpatial _ _ (quietNativeToActual _ _ _
        (⟨0,0,0,0,0,transported testC p.y⟩:SAQG.Quantum.MaterialTwelveRows.Vector)) i=_
    rw [hOff]
    exact congrFun C i
  · change measuredQuietLoweredSpatial _ _ (quietNativeToActual _ _ _
        (⟨0,0,0,0,0,transported testZ p.y⟩:SAQG.Quantum.MaterialTwelveRows.Vector)) i=_
    rw [hOff]
    exact congrFun Z i
  · change measuredQuietLoweredSpatial _ _ (quietNativeToActual _ _ _ (nativeNormalBasis p 4)) i=_
    rw [hWidth]
    exact congrFun W i
  · exact congrFun Hθ i

def actualQuietMeasuredSpatialBlock (p : Reference) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => measuredQuietLoweredSpatial (physicalQuietParams p p.η) p.y
    (quietNativeToActual p.η p.y p.θ (nativeNormalBasis p j)) i

theorem actual_quiet_measured_spatial_rank_six
    (p : Reference) (R : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ x∈Ioo (-R) R, 0<S p.S0 x^2-p.d^2 ∧ 0<1-(B₁ p.S0 p.d x)^2-(f₁ p.S0 p.d x)^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0)) :
    (actualQuietMeasuredSpatialBlock p).det≠0 := by
  have h : actualQuietMeasuredSpatialBlock p=actualResponse p := by
    ext i j
    exact measured_native_six_spatial_block p R hp hR hT hF i j
  rw [h]
  exact actual_six_spatial_determinant p hp.dpos hp.radius hp.κpos hp.k_ne hp.θpos hp.θπ
    hp.apos hp.bpos hp.mix

#print axioms measured_native_six_spatial_block
#print axioms actual_quiet_measured_spatial_rank_six
end
end SAQG.Sections.Gravity.MaterialGramConnection
