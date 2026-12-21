import Gravity.MaterialQuietCKRegistration
import Gravity.MaterialLiteralThirdControl
import Gravity.MaterialMeasuredRankClosure

/-! Actual decoded native E₁, E₂, E₃ columns have exact registered
(P,Q) values in the physical temporal table at the quiet lower jet. -/
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank (equator_positive_radius)
open SAQG.Quantum.MaterialTwelveRows (SourceRange Vector markBasis)
open SAQG.Quantum.MaterialCauchyControl (originA R0 E3)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1500000

private theorem quiet_decoded_offset_equals (p : Reference) (η : ℝ) (hp : SourceRange p)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0)) (i : NativeColumns) (w : FieldOffsets)
    (hw : offsetTangentLinear (physicalQuietParams p η) (materialRingPoint p.y,0) w=
      quietNativeToActual η p.y p.θ (manuscriptNativeColumn p i)) :
    decodedOffsetLift (physicalQuietParams p η) (materialRingPoint p.y,0)
      (quietNativeToActual η p.y p.θ (manuscriptNativeColumn p i))=w := by
  let c := physicalQuietParams p η
  have hR : 0<S c.S0 (cx (materialRingPoint p.y,0))^2-c.d^2 := by
    simpa [c,physicalQuietParams,materialRingPoint,cx,S] using hp.radius
  apply quiet_actual_offset_injective c (materialRingPoint p.y) hp.κpos hp.k_ne hp.θpos hp.θπ hR hF
  exact (manuscript_native_column_lifts p η hp hF i).trans hw.symm

theorem literal_quiet_CK_normalized_mark_controls
    (p : Reference) (η : ℝ) (hp : SourceRange p)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0))
    (hM : ∀ a, AnalyticAt ℝ (movingActualMark (physicalQuietParams p η)) (equatorAngularJet a)) :
    let c := physicalQuietParams p η
    let A := actualCKMap c (actualQuietCKJet p.y) (actualQuietCompletion p η)
    let mark := fun j => (A (actualQuietLiftColumn p η j) 10,A (actualQuietLiftColumn p η j) 11)
    mark (.inl (.inr 0))=(1,0) ∧ mark (.inl (.inr 1))=(0,1) ∧ mark (.inr 0)=(0,0) := by
  dsimp only
  let c := physicalQuietParams p η
  have hs := quiet_decoded_offset_equals p η hp hF (.inr (.inl 0)) _
      (literal_relative_slip_is_native p η hp hF)
  have hφ := quiet_decoded_offset_equals p η hp hF (.inr (.inl 1)) _
      (literal_normalized_phase_control_is_native p η hF)
  have hg := quiet_decoded_offset_equals p η hp hF (.inr (.inr 0)) _
      (literal_compensated_third_control_is_native p η hF)
  have hC₀ : actualQuietLiftColumn p η (.inl (.inr 0))=quietSlipOffset c p.y := hs
  have hC₁ : actualQuietLiftColumn p η (.inl (.inr 1))=quietPhaseOffset c := hφ
  have hC₂ : actualQuietLiftColumn p η (.inr 0)=quietE3Offset c (originA p) (R0 p) := hg
  rw [hC₀,hC₁,hC₂,actual_quiet_CK_mark_rows_are_registered _ _ (hM _),
    actual_quiet_CK_mark_rows_are_registered _ _ (hM _),actual_quiet_CK_mark_rows_are_registered _ _ (hM _)]
  have hB : B c.S0 c.d 0≠0 := (equator_positive_radius p.S0 p.d hp.radius).ne'
  obtain ⟨h1,h2⟩ := literal_quiet_two_registration_readings c p.y hp.apos.ne' hp.mix hp.κpos
    hp.dpos hp.compact_radius hp.θpos hp.θπ hB hF hM
  exact ⟨h1,h2,literal_quiet_E3_registration_zero c p.y _ _ hp.apos.ne' hp.mix hp.κpos
    hp.dpos hp.compact_radius hp.radius hp.θpos hp.θπ hF hM⟩

#print axioms literal_quiet_CK_normalized_mark_controls
end
end SAQG.Sections.Gravity.MaterialGramConnection
