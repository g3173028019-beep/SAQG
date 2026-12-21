import Gravity.MaterialLiteralTransverseBlockCore

/-! The actual covariant second forms of two quiet radial/axial
directions remain in the block subalgebra. Their off-block traces
vanish by the exact zero-offset source factorization. -/
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1450000

theorem actual_offblock_transverse_zero
    (p : ChartParameters) (t x z y dz dx ez ex : ℝ)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) ((t,x,z,y),0))
    (R : M3) (hR : Off R) :
    let q : MovingInput := ((t,x,z,y),0)
    let u := nativeQuietDirection 0 dz dx 0
    let v := nativeQuietDirection 0 ez ex 0
    targetPair p.κ (0,GInv 0 p.θ 0*R*G 0 p.θ 0)
      (secondForm (movingLaboratory p) (movingU p) (movingInv p) u v q)=0 := by
  dsimp only
  let M := (secondForm (movingLaboratory p) (movingU p) (movingInv p)
    (nativeQuietDirection 0 dz dx 0) (nativeQuietDirection 0 ez ex 0) ((t,x,z,y),0)).2
  let G₀ := G 0 p.θ 0
  let C := GInv 0 p.θ 0
  have hM : Block M := actual_quiet_transverse_second_is_block p t x z y dz dx ez ex hF
  have hL : G₀*C=1 := G_inverse 0 p.θ 0
  have hR' : C*G₀=1 := mul_eq_one_comm.mp hL
  have hB : Block (G₀*M*C) :=
    block_mul (block_mul (literal_G_block 0 p.θ 0) hM) (literal_GInv_block 0 p.θ 0)
  have hc : C*(G₀*M*C)*G₀=M := by
    calc
      _=(C*G₀)*M*(C*G₀) := by simp only [Matrix.mul_assoc]
      _=_ := by simp [hR']
  have hp := pair_conjugation p.κ C G₀ R (G₀*M*C) hL
  have hp0 : pair p.κ R (G₀*M*C)=0 := by
    simp [pair,trace_block_off R (G₀*M*C) hR hB]
  rw [hc,hp0] at hp
  unfold targetPair laboratoryPair
  simp only [Pi.zero_apply,zero_mul,neg_zero,add_zero,zero_add]
  exact hp

#print axioms actual_offblock_transverse_zero
end
end SAQG.Sections.Gravity.MaterialGramConnection

