import Gravity.MaterialCKMeasuredMatrixDeck
/-! The actual completed z matrix has the same inverse scalar readings
in the two native angular representatives. Invertibility at the
registered image is proved, not required as a further hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialExterior
  (originalRegisteredOffsetTwist original_registered_offset_twist_involutive)
attribute [local irreducible] movingLaboratory movingU movingInv

theorem original_z_completed_inverse_preserves_registered_scalar_readings
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (r : Fin 13 → ℝ)
    (H : DeckLowerAdmissibility p j) (h : (analyticCKMatrix p j N).det ≠ 0) :
    (originalZCompleted p (registeredCKLowerJet j) (physicalDeckTangent N))⁻¹ *ᵥ r =
      originalRegisteredOffsetTwist ((originalZCompleted p j N)⁻¹ *ᵥ r) := by
  let M := originalZCompleted p j N
  let D := originalZCompleted p (registeredCKLowerJet j) (physicalDeckTangent N)
  let T := originalRegisteredOffsetTwist
  have eq (v : FieldOffsets) : D *ᵥ T v = M *ᵥ v :=
    (original_actual_early_completed_z_x_deck p j N v H).1
  have ui : IsUnit M := (M.isUnit_iff_isUnit_det).mpr
    (isUnit_iff_ne_zero.mpr (original_spatial_stage_completions_nonsingular p j N h).1)
  have mi := Matrix.mulVec_injective_iff_isUnit.mpr ui
  have di : Function.Injective (D *ᵥ ·) := by
    intro a b e
    have E : M *ᵥ T a=M *ᵥ T b := by
      simp only [←eq, T, original_registered_offset_twist_involutive, e]
    have Q := congrArg T (mi E)
    simpa only [T,original_registered_offset_twist_involutive] using Q
  have du : IsUnit D := Matrix.mulVec_injective_iff_isUnit.mp di
  apply di
  change D *ᵥ (D⁻¹ *ᵥ r)=D *ᵥ T (M⁻¹ *ᵥ r)
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv D (D.isUnit_iff_isUnit_det.mp du),Matrix.one_mulVec,eq,
    Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp ui),Matrix.one_mulVec]

#print axioms original_z_completed_inverse_preserves_registered_scalar_readings
end SAQG.Sections.Gravity.MaterialGramConnection

