import Gravity.MaterialLiteralQuietRank13
import Gravity.MaterialMarkChart
import Gravity.MaterialGramFieldChart

/-! Close the admissibility and angular-mark analyticity hypotheses of
the exact geometric quiet-ring rank theorem from the manuscript range. -/
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1800000
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark analyticCKMatrix

theorem literal_quiet_reference_CK_nonsingular (p : Reference) (hp : SourceRange p) :
    (analyticCKMatrix (physicalQuietParams p p.η) (actualQuietCKJet p.y)
      (actualQuietCompletion p p.η)).det≠0 := by
  let c := physicalQuietParams p p.η
  obtain ⟨R,hR,hTube⟩ := meridian_tube_exists p.S0 p.d hp.radius
  have hx (y : ℝ) : cx (materialRingPoint y,0)∈Ioo (-R) R := by
    change (0:ℝ)∈Ioo (-R) R
    exact ⟨neg_lt_zero.mpr hR,hR⟩
  have hF (y : ℝ) : AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c)
      (materialRingPoint y,0) :=
    actual_moving_full_target_analytic c
      (moving_actual_field_analytic c R hR hp.dpos.ne' hTube _ (hx y))
  have hκ : 0<c.κ := hp.κpos
  have hM (y : ℝ) : AnalyticAt ℝ (movingActualMark c) (equatorAngularJet y) := by
    have hn : 0<normSq c.κ (lieRate (movingU c) (movingInv c) equatorAngleDirection (materialRingPoint y,0)) := by
      change 0<normSq c.κ (lieRate (movingU c) (movingInv c) (nativeQuietDirection 0 0 0 1)
        (materialRingPoint y,0))
      rw [literal_quiet_angular_compact_current c y (hF y).compact]
      unfold normSq
      rw [pair_conjugation _ _ _ _ _ (G_inverse 0 c.θ 0)]
      change 0<normSq c.κ (J y)
      rw [actual_J_norm]
      positivity
    change AnalyticAt ℝ (movingActualMark c) ((materialRingPoint y,0),equatorAngleDirection)
    exact actual_moving_mark_analytic c R hR hp.dpos.ne' hp.apos.ne' hp.mix hTube
      (materialRingPoint y,0) equatorAngleDirection (hx y) hn
  exact actual_literal_quiet_thirteen_rows_nonsingular p R hp hR hTube (hF p.y) hM

#print axioms literal_quiet_reference_CK_nonsingular
end
end SAQG.Sections.Gravity.MaterialGramConnection
