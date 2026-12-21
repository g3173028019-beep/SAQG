import Gravity.MaterialCKMeasuredMatrixDeck
import Gravity.MaterialCKQuietXLaunchSolve
/-! The actual completed x matrix has the same inverse scalar readings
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

theorem original_x_completed_inverse_preserves_registered_scalar_readings
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (r : Fin 13 → ℝ)
    (H : DeckLowerAdmissibility p j) (h : (analyticCKMatrix p j N).det ≠ 0) :
    (originalXCompleted p (registeredCKLowerJet j) (physicalDeckTangent N))⁻¹ *ᵥ r =
      originalRegisteredOffsetTwist ((originalXCompleted p j N)⁻¹ *ᵥ r) := by
  let M := originalXCompleted p j N
  let D := originalXCompleted p (registeredCKLowerJet j) (physicalDeckTangent N)
  let T := originalRegisteredOffsetTwist
  have eq (v : FieldOffsets) : D *ᵥ T v = M *ᵥ v :=
    (original_actual_early_completed_z_x_deck p j N v H).2
  have ui : IsUnit M := (M.isUnit_iff_isUnit_det).mpr
    (isUnit_iff_ne_zero.mpr (original_spatial_stage_completions_nonsingular p j N h).2)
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

private theorem quiet_x_deck_rate_add (v w : MovingInput) :
    registeredDeckRate (v+w)=registeredDeckRate v+registeredDeckRate w := by
  apply Prod.ext
  · rfl
  · exact originalRegisteredOffsetTwist.map_add v.2 w.2

private theorem quiet_x_deck_rate_scale (c : ℝ) (v : MovingInput) :
    registeredDeckRate (c • v)=c • registeredDeckRate v := by
  apply Prod.ext
  · rfl
  · exact originalRegisteredOffsetTwist.map_smul c v.2

private theorem quiet_x_deck_offset (v : FieldOffsets) :
    offsetDirection (originalRegisteredOffsetTwist v)=registeredDeckRate (offsetDirection v) := rfl


/-- The ordinary velocity keeps the actual laboratory-coordinate
direction from the quiet z anchor, even at nonzero incoming tilt. -/
theorem original_actual_x_launch_keeps_spacetime_rate
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (r : Fin 7→ℝ) (c : Fin 5→ℝ) (g : ℝ) :
    (originalXLaunchVelocity p j N r c g).1=(j.spatialRate 1).1 := by
  simp [originalXLaunchVelocity,offsetDirection,Prod.add_def,Prod.smul_def]

theorem original_actual_x_launch_on_registered_deck
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (r : Fin 7→ℝ) (c : Fin 5→ℝ) (g : ℝ)
    (H : DeckLowerAdmissibility p j) (rank : (analyticCKMatrix p j N).det ≠ 0) :
    originalXLaunchVelocity p (registeredCKLowerJet j) (physicalDeckTangent N) r c g =
      registeredDeckRate (originalXLaunchVelocity p j N r c g) := by
  let jd := registeredCKLowerJet j
  let Nd := physicalDeckTangent N
  have dl : offsetDirection (xLaunchLinearOffset p jd Nd r c)=
      registeredDeckRate (offsetDirection (xLaunchLinearOffset p j N r c)) :=
    (congrArg offsetDirection
      (original_x_completed_inverse_preserves_registered_scalar_readings p j N
        (xLaunchRowsRequest r c) H rank)).trans (quiet_x_deck_offset _)
  have dn : offsetDirection (xLaunchNormOffset p jd Nd)=
      registeredDeckRate (offsetDirection (xLaunchNormOffset p j N)) :=
    (congrArg offsetDirection
      (original_x_completed_inverse_preserves_registered_scalar_readings p j N
        xLaunchNormRequest H rank)).trans (quiet_x_deck_offset _)
  have base : jd.spatialRate 1+offsetDirection (xLaunchLinearOffset p jd Nd r c)=
      registeredDeckRate (j.spatialRate 1+offsetDirection (xLaunchLinearOffset p j N r c)) := by
    rw [quiet_x_deck_rate_add,dl]
    rfl
  have normal :
      offsetTangentLinear p jd.point (xLaunchNormOffset p jd Nd)=
      physicalDeckTangent (offsetTangentLinear p j.point (xLaunchNormOffset p j N)) := by
    change actualChartVelocity p (registeredDeck j.point)
      (offsetDirection (xLaunchNormOffset p jd Nd))=
      physicalDeckTangent (actualChartVelocity p j.point
        (offsetDirection (xLaunchNormOffset p j N)))
    rw [dn]
    exact original_material_chart_velocity_deck p j.point _ H.fields H.fieldsDeck
  have velo :
      actualChartVelocity p jd.point (jd.spatialRate 1+offsetDirection (xLaunchLinearOffset p jd Nd r c))=
      physicalDeckTangent (actualChartVelocity p j.point
        (j.spatialRate 1+offsetDirection (xLaunchLinearOffset p j N r c))) := by
    rw [base]
    exact original_material_chart_velocity_deck p j.point _ H.fields H.fieldsDeck
  have root : xLaunchStableRoot p jd Nd r c g=xLaunchStableRoot p j N r c g := by
    unfold xLaunchStableRoot
    dsimp only
    rw [normal,velo]
    simp only [original_material_deck_pair_invariant]
  change (jd.spatialRate 1+offsetDirection (xLaunchLinearOffset p jd Nd r c))+
      xLaunchStableRoot p jd Nd r c g • offsetDirection (xLaunchNormOffset p jd Nd)=_
  rw [base,dn,root,←quiet_x_deck_rate_scale,←quiet_x_deck_rate_add]
  rfl

#print axioms original_x_completed_inverse_preserves_registered_scalar_readings
#print axioms original_actual_x_launch_on_registered_deck
#print axioms original_actual_x_launch_keeps_spacetime_rate
end SAQG.Sections.Gravity.MaterialGramConnection
