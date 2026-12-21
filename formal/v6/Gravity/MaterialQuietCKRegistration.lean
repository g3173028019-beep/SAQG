import Gravity.MaterialActualCKQuietRows
import Gravity.MaterialQuietRegistrationControls

/-! The P and Q rows of the actual covariant temporal map on the literal
quiet lower jet coincide with the measured ring registrations. -/
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (SourceRange tangentReads)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1000000

private theorem equator_angular_jet_has_deriv (y : ℝ) :
    HasDerivAt equatorAngularJet (equatorAngleDirection,0) y := by
  let w : MovingInput×MovingInput := (equatorAngleDirection,0)
  let z := equatorAngularJet 0
  have he : (fun s : ℝ => z+id s • w)=equatorAngularJet := by
    funext s
    simp [w,z,equatorAngularJet,equatorPoint,equatorAngleDirection]
  have h := ((hasDerivAt_id y).smul_const w).const_add z
  rw [he] at h
  simpa only [one_smul] using h

theorem actual_quiet_CK_Q_is_registered (c : ChartParameters) (y : ℝ)
    (hM : AnalyticAt ℝ (movingActualMark c) (equatorAngularJet y)) :
    localJetQ (movingActualMark c) (actualQuietCKJet y).angular=
      covectorQ (movingActualMark c) equatorAngularJet y := by
  have hP : DifferentiableAt ℝ (covectorP (movingActualMark c)) (equatorAngularJet y) :=
    hM.fderiv.differentiableAt.clm_comp (differentiableAt_const _)
  symm
  apply local_jet_Q_eq
  · rfl
  · exact equator_angular_jet_has_deriv y
  · exact hP

theorem actual_quiet_CK_mark_rows_are_registered (c : ChartParameters) (y : ℝ)
    (hM : AnalyticAt ℝ (movingActualMark c) (equatorAngularJet y))
    (N : Tangent) (w : FieldOffsets) :
    (actualCKMap c (actualQuietCKJet y) N w (10:Fin 13),
      actualCKMap c (actualQuietCKJet y) N w (11:Fin 13))=
      (covectorP (movingActualMark c) (equatorAngularJet y) (offsetDirection w),
        covectorQ (movingActualMark c) equatorAngularJet y (offsetDirection w)) := by
  apply Prod.ext
  · rfl
  · change localJetQ (movingActualMark c) (actualQuietCKJet y).angular (offsetDirection w)=_
    rw [actual_quiet_CK_Q_is_registered c y hM]

theorem actual_quiet_ck_tangent_map_on_decoded_column
    (p : Reference) (η R : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hTube : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0))
    (N : Tangent) (col : NativeColumns) (row : Fin 4) :
    let c := physicalQuietParams p η
    let q : MovingInput := (materialRingPoint p.y,0)
    let W := quietNativeToActual η p.y p.θ (manuscriptNativeColumn p col)
    actualCKMap c (actualQuietCKJet p.y) N (decodedOffsetLift c q W)
      (Fin.castAdd 3 (Fin.castAdd 6 row))=
      tangentReads p (manuscriptNativeColumn p col) row := by
  dsimp only
  have H := actual_native_tangent_rows_read_lifted_controls p η R hp hR hTube hF row col
  dsimp only at H
  rw [actual_CK_map_entries]
  simp only [Fin.addCases_left]
  fin_cases row <;> exact H

#print axioms actual_quiet_ck_tangent_map_on_decoded_column
#print axioms actual_quiet_CK_Q_is_registered
#print axioms actual_quiet_CK_mark_rows_are_registered
end
end SAQG.Sections.Gravity.MaterialGramConnection
