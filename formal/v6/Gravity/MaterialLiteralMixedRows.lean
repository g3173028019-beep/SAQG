import Gravity.MaterialLiteralMixedRowsCore

/-! The actual first two mixed angular cross rows on native off-block
columns, in the same ambient target as the material CK matrix. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1050000

def measuredQuietMixedMinor (p : ChartParameters) (y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let q : MovingInput := (materialRingPoint y,0)
  let X := nativeQuietDirection 0 0 1 0
  let Z := nativeQuietDirection 0 1 0 0
  let Y := nativeQuietDirection 0 0 0 1
  let F := movingLaboratory p
  let U := movingU p
  let I := movingInv p
  let Nc := actualOffBlockColumn p (Rc (ju y) (jv y))
  let Nz := actualOffBlockColumn p (Rz (ju y) (jv y))
  let Bx := secondForm F U I X Y q
  let Bz := secondForm F U I Z Y q
  !![-2*targetPair p.κ Nc Bx,-2*targetPair p.κ Nz Bx;
      (-2:ℝ)*targetPair p.κ Nc Bz,-2*targetPair p.κ Nz Bz]

theorem measured_quiet_mixed_minor_nonsingular (p : ChartParameters) (y : ℝ)
    (hd : p.d≠0) (hB : 0<p.S0^2-p.d^2)
    (hA : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (materialRingPoint y,0))
    (hκ : 0<p.κ) (hk : p.k≠0) (hθ : 0<p.θ) (hθp : p.θ<Real.pi) :
    (measuredQuietMixedMinor p y).det=
      (1/Real.sqrt 2)*((3*p.κ/2)*centralRate p.κ)*(3*p.κ*p.k*(1+Real.cos p.θ)/4) ∧
    (measuredQuietMixedMinor p y).det≠0 := by
  obtain ⟨hcX,hcZ⟩ := actual_quiet_offblock_mixed_spatial_rows p y hd hB hA (Rc (ju y) (jv y))
  obtain ⟨hzX,hzZ⟩ := actual_quiet_offblock_mixed_spatial_rows p y hd hB hA (Rz (ju y) (jv y))
  have hRows : measuredQuietMixedMinor p y =
      !![xyc p.κ p.k p.θ (shearRate p.a p.b) y,xyz p.κ p.k p.θ (shearRate p.a p.b) y;
         zyc p.κ p.k p.θ y,zyz p.κ p.k p.θ y] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hcX
    · exact hzX
    · exact hcZ
    · exact hzZ
  rw [hRows]
  exact actual_off_block_minor p.κ p.k p.θ (shearRate p.a p.b) y hκ hk hθ hθp

#print axioms measured_quiet_mixed_minor_nonsingular
end
end SAQG.Sections.Gravity.MaterialGramConnection

