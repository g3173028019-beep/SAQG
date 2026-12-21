import Gravity.MaterialMeasuredSpatialOrder
import Gravity.MaterialLiteralMixedRows
import Gravity.MaterialLiteralTransverseBlock
import Quantum.MaterialExtrinsic

/-! Complete measured six-row spatial reading for every transported
physical off-block normal column, exactly compared to its native table. -/
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1200000

private theorem transported_physical_off (R : M3) (h : Off R) (y : ℝ) :
    Off (transported R y) := by
  intro i j hij
  unfold transported Ad
  rw [t3,E_diagonal,E_diagonal]
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal,h i j hij]

theorem measured_offblock_column_exact (p : Reference) (hp : SourceRange p)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0)) (R : M3) (hR : Off R) :
    let c := physicalQuietParams p p.η
    let N := actualOffBlockColumn c (transported R p.y)
    measuredQuietLoweredSpatial c p.y N=compactColumn p R := by
  dsimp only
  let c := physicalQuietParams p p.η
  let R' := transported R p.y
  have hRT := transported_physical_off R hR p.y
  have h0 := fun dz dx ez ex =>
    actual_offblock_transverse_zero c 0 0 0 p.y dz dx ez ex hF R' hRT
  have hyy := actual_quiet_offblock_yy_row c p.y R' hF
  obtain ⟨hxy,hzy⟩ := actual_quiet_offblock_mixed_spatial_rows c p.y hp.dpos.ne' hp.radius hF R'
  rw [compactColumn_eq p R hp.dpos hp.radius hR]
  funext i
  fin_cases i <;>
    simp only [measuredQuietLoweredSpatial,manuscriptSpatialPairOrder,quietNativeTangentDir,
      Matrix.cons_val_zero',Matrix.cons_val_succ',Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.succ_mk,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one]
  · rw [show targetPair c.κ (actualOffBlockColumn c R')
      (secondForm (movingLaboratory c) (movingU c) (movingInv c)
        (nativeQuietDirection 0 0 1 0) (nativeQuietDirection 0 0 1 0)
        (materialRingPoint p.y,0))=0 from h0 0 1 0 1]
    ring
  · have hy : (-2:ℝ)*targetPair c.κ (actualOffBlockColumn c R')
      (secondForm (movingLaboratory c) (movingU c) (movingInv c)
        (nativeQuietDirection 0 0 0 1) (nativeQuietDirection 0 0 0 1)
        (materialRingPoint p.y,0))=
      (-2:ℝ)*pair c.κ (bracket t3 (J p.y)) R' := hyy
    rw [hy]
    rw [show opVelocity J p.y=bracket t3 (J p.y) from (actual_J_angular_derivative p.y).deriv]
    rfl
  · exact hxy
  · exact hzy
  · rw [show targetPair c.κ (actualOffBlockColumn c R')
      (secondForm (movingLaboratory c) (movingU c) (movingInv c)
        (nativeQuietDirection 0 1 0 0) (nativeQuietDirection 0 1 0 0)
        (materialRingPoint p.y,0))=0 from h0 1 0 1 0]
    ring
  · rw [show targetPair c.κ (actualOffBlockColumn c R')
      (secondForm (movingLaboratory c) (movingU c) (movingInv c)
        (nativeQuietDirection 0 1 0 0) (nativeQuietDirection 0 0 1 0)
        (materialRingPoint p.y,0))=0 from h0 1 0 0 1]
    ring

#print axioms measured_offblock_column_exact
end
end SAQG.Sections.Gravity.MaterialGramConnection

