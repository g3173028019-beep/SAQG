import Gravity.MaterialQuietTimeCompact
import Gravity.MaterialQuietXZCompact
import Gravity.MaterialLiteralYYRow

/-! Literal first four rows of the measured13-row reference table:
all four source tangent currents in the exact lifted field, and all
four readings on every actual lifted native control column. -/
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (SourceRange Vector tangentBasis tangentTriple tangentReads)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1250000

def quietNativeTangentDir : Fin 4→MovingInput :=
  ![nativeQuietDirection 1 0 0 0,nativeQuietDirection 0 1 0 0,
    nativeQuietDirection 0 0 1 0,nativeQuietDirection 0 0 0 1]

theorem literal_quiet_tangent_basis
    (p : Reference) (η R : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hTube : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0))
    (i : Fin 4) :
    let c := physicalQuietParams p η
    targetVelocity (movingLaboratory c) (movingU c) (movingInv c)
      (quietNativeTangentDir i) (materialRingPoint p.y,0)=
    quietNativeToActual η p.y p.θ (tangentBasis p i) := by
  dsimp only
  let c := physicalQuietParams p η
  have hC : c.d≠0 := hp.dpos.ne'
  have hB : 0<c.S0^2-c.d^2 := hp.radius
  obtain ⟨hX,hZ⟩ := literal_quiet_transverse_compact_currents c p.y hC hB hF.compact
  have hY := literal_quiet_angular_compact_current c p.y hF.compact
  fin_cases i
  all_goals simp only [quietNativeTangentDir,tangentBasis,Matrix.cons_val_zero',Matrix.cons_val_succ']
  · exact literal_full_native_quiet_time_tangent p η R 1 hp hR hTube hF
  · apply Prod.ext
    · exact quiet_native_lab_tangent_actual p η R 0 1 0 0 hp hR hTube hF
    · change lieRate (movingU c) (movingInv c) (nativeQuietDirection 0 1 0 0) (materialRingPoint p.y,0)=_
      rw [hZ]
      simp [quietNativeToActual,tangentTriple,c,physicalQuietParams]
  · apply Prod.ext
    · exact quiet_native_lab_tangent_actual p η R 0 0 1 0 hp hR hTube hF
    · change lieRate (movingU c) (movingInv c) (nativeQuietDirection 0 0 1 0) (materialRingPoint p.y,0)=_
      rw [hX]
      simp [quietNativeToActual,tangentTriple,c,physicalQuietParams]
  · apply Prod.ext
    · exact quiet_native_lab_tangent_actual p η R 0 0 0 1 hp hR hTube hF
    · change lieRate (movingU c) (movingInv c) (nativeQuietDirection 0 0 0 1) (materialRingPoint p.y,0)=_
      rw [hY]
      simp [quietNativeToActual,tangentTriple,c,physicalQuietParams]

theorem actual_native_tangent_rows_read_lifted_controls
    (p : Reference) (η R : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hTube : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0))
    (row : Fin 4) (col : NativeColumns) :
    let c := physicalQuietParams p η
    let q : MovingInput := (materialRingPoint p.y,0)
    let V := quietNativeToActual η p.y p.θ (manuscriptNativeColumn p col)
    targetPair p.κ (offsetTangentLinear c q (decodedOffsetLift c q V))
      (targetVelocity (movingLaboratory c) (movingU c) (movingInv c) (quietNativeTangentDir row) q)=
      tangentReads p (manuscriptNativeColumn p col) row := by
  dsimp only
  have hv := manuscript_native_column_lifts p η hp hF col
  dsimp only at hv
  rw [hv,literal_quiet_tangent_basis p η R hp hR hTube hF row,
    targetPair_symm,quiet_native_to_actual_isometry,
    SAQG.Quantum.MaterialTwelveRows.reads_are_pairings]
  fin_cases row <;>
    simp [tangentBasis,Matrix.cons_val_zero',Matrix.cons_val_succ']

#print axioms literal_quiet_tangent_basis
#print axioms actual_native_tangent_rows_read_lifted_controls
end
end SAQG.Sections.Gravity.MaterialGramConnection

