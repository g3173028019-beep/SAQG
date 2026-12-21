import Gravity.MaterialQuietActualYY

/-! Exact yy compact source row on the physical off-block normals.
The arc and planar entries vanish in this contraction by the prescribed
normal's literal zero laboratory component. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 950000

theorem literal_quiet_B_equator (p : ChartParameters) : literalQuietB p 0 0=G 0 p.θ 0 := by
  simp [literalQuietB,centralSource,axialSource,cx,cz,f,Z,E_zero]

theorem literal_quiet_middle_inverse (p : ChartParameters) (y : ℝ) :
    movingInv p (materialRingPoint y,0)*P0 y=GInv 0 p.θ 0 := by
  let C := movingInv p (materialRingPoint y,0)*P0 y
  have hl : C*literalQuietB p 0 0=1 := literal_quiet_inv_body p 0 0 0 y
  rw [literal_quiet_B_equator] at hl
  calc
    C=C*1 := (Matrix.mul_one _).symm
    _=C*(G 0 p.θ 0*GInv 0 p.θ 0) := by rw [G_inverse]
    _=GInv 0 p.θ 0 := by rw [←Matrix.mul_assoc,hl,Matrix.one_mul]

theorem literal_quiet_angular_compact_current (p : ChartParameters) (y : ℝ)
    (h : AnalyticAt ℝ (movingU p) (materialRingPoint y,0)) :
    lieRate (movingU p) (movingInv p) (nativeQuietDirection 0 0 0 1) (materialRingPoint y,0)=
      GInv 0 p.θ 0*J y*G 0 p.θ 0 := by
  have hY := literal_quiet_angular_body p 0 0 0 y h
  change lieRate (movingU p) (movingInv p) (nativeQuietDirection 0 0 0 1) (materialRingPoint y,0)=
    (movingInv p (materialRingPoint y,0)*P0 y)*J y*literalQuietB p 0 0 at hY
  rw [hY,literal_quiet_middle_inverse,literal_quiet_B_equator]

theorem actual_quiet_offblock_yy_row (p : ChartParameters) (y : ℝ) (R : M3)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (materialRingPoint y,0)) :
    let q : MovingInput := (materialRingPoint y,0)
    let v := nativeQuietDirection 0 0 0 1
    (-2:ℝ)*targetPair p.κ (0,GInv 0 p.θ 0*R*G 0 p.θ 0)
      (secondForm (movingLaboratory p) (movingU p) (movingInv p) v v q)=
      (-2:ℝ)*pair p.κ (bracket t3 (J y)) R := by
  dsimp only
  have H := actual_quiet_angular_squared_compact_second p 0 0 0 y h
  dsimp only at H
  change _=(movingInv p (materialRingPoint y,0)*P0 y)*bracket t3 (J y)*literalQuietB p 0 0 at H
  rw [literal_quiet_middle_inverse,literal_quiet_B_equator] at H
  unfold targetPair laboratoryPair
  simp only [Pi.zero_apply,zero_mul,neg_zero,add_zero,zero_add]
  rw [materialRingPoint,H,pair_conjugation p.κ _ _ _ _ (G_inverse 0 p.θ 0),pair_symm p.κ R]

#print axioms literal_quiet_middle_inverse
#print axioms literal_quiet_angular_compact_current
#print axioms actual_quiet_offblock_yy_row
end
end SAQG.Sections.Gravity.MaterialGramConnection

