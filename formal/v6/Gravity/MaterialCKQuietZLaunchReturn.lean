import Gravity.MaterialCKQuietZCompletedDeck
import Gravity.MaterialCKQuietZLaunchSolve
import Gravity.MaterialCKFreeData

/-! The exact nonlinear z launch, including its finite normalization,
descends through the physical registered deck. The sine and its
negative angular derivative are unchanged scalar readings. -/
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

private theorem quiet_z_deck_rate_add (v w : MovingInput) :
    registeredDeckRate (v+w)=registeredDeckRate v+registeredDeckRate w := by
  apply Prod.ext
  · rfl
  · exact originalRegisteredOffsetTwist.map_add v.2 w.2

private theorem quiet_z_deck_rate_scale (c : ℝ) (v : MovingInput) :
    registeredDeckRate (c • v)=c • registeredDeckRate v := by
  apply Prod.ext
  · rfl
  · exact originalRegisteredOffsetTwist.map_smul c v.2

private theorem quiet_z_deck_offset (v : FieldOffsets) :
    offsetDirection (originalRegisteredOffsetTwist v)=registeredDeckRate (offsetDirection v) := rfl


/-- The ordinary velocity keeps the actual laboratory-coordinate
direction from the quiet z anchor, even at nonzero mark tilt. -/
theorem original_actual_z_launch_keeps_spacetime_rate
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (b q g : ℝ) :
    (originalZLaunchVelocity p j N b q g).1=(j.spatialRate 0).1 := by
  simp [originalZLaunchVelocity,offsetDirection,Prod.add_def,Prod.smul_def]

theorem original_actual_z_launch_on_registered_deck
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (b q g : ℝ)
    (H : DeckLowerAdmissibility p j) (rank : (analyticCKMatrix p j N).det ≠ 0) :
    originalZLaunchVelocity p (registeredCKLowerJet j) (physicalDeckTangent N) b q g =
      registeredDeckRate (originalZLaunchVelocity p j N b q g) := by
  let jd := registeredCKLowerJet j
  let Nd := physicalDeckTangent N
  have dl : offsetDirection (zLaunchLinearOffset p jd Nd b q)=
      registeredDeckRate (offsetDirection (zLaunchLinearOffset p j N b q)) :=
    (congrArg offsetDirection
      (original_z_completed_inverse_preserves_registered_scalar_readings p j N
        (zLaunchLinearRequest b q) H rank)).trans (quiet_z_deck_offset _)
  have dn : offsetDirection (zLaunchNormOffset p jd Nd)=
      registeredDeckRate (offsetDirection (zLaunchNormOffset p j N)) :=
    (congrArg offsetDirection
      (original_z_completed_inverse_preserves_registered_scalar_readings p j N
        zLaunchNormRequest H rank)).trans (quiet_z_deck_offset _)
  have base : jd.spatialRate 0+offsetDirection (zLaunchLinearOffset p jd Nd b q)=
      registeredDeckRate (j.spatialRate 0+offsetDirection (zLaunchLinearOffset p j N b q)) := by
    rw [quiet_z_deck_rate_add,dl]
    rfl
  have normal :
      offsetTangentLinear p jd.point (zLaunchNormOffset p jd Nd)=
      physicalDeckTangent (offsetTangentLinear p j.point (zLaunchNormOffset p j N)) := by
    change actualChartVelocity p (registeredDeck j.point)
      (offsetDirection (zLaunchNormOffset p jd Nd))=
      physicalDeckTangent (actualChartVelocity p j.point
        (offsetDirection (zLaunchNormOffset p j N)))
    rw [dn]
    exact original_material_chart_velocity_deck p j.point _ H.fields H.fieldsDeck
  have velo :
      actualChartVelocity p jd.point (jd.spatialRate 0+offsetDirection (zLaunchLinearOffset p jd Nd b q))=
      physicalDeckTangent (actualChartVelocity p j.point
        (j.spatialRate 0+offsetDirection (zLaunchLinearOffset p j N b q))) := by
    rw [base]
    exact original_material_chart_velocity_deck p j.point _ H.fields H.fieldsDeck
  have root : zLaunchStableRoot p jd Nd b q g=zLaunchStableRoot p j N b q g := by
    unfold zLaunchStableRoot
    dsimp only
    rw [normal,velo]
    simp only [original_material_deck_pair_invariant]
  change (jd.spatialRate 0+offsetDirection (zLaunchLinearOffset p jd Nd b q))+
      zLaunchStableRoot p jd Nd b q g • offsetDirection (zLaunchNormOffset p jd Nd)=_
  rw [base,dn,root,←quiet_z_deck_rate_scale,←quiet_z_deck_rate_add]
  rfl

/-- Deck invariance for the literal source sine and negative angular
derivative of that sine. These are scalar readings, not flipped offsets. -/
theorem original_actual_z_harmonic_launch_returns
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (n : ℕ) (δ y g : ℝ)
    (H : DeckLowerAdmissibility p j) (rank : (analyticCKMatrix p j N).det ≠ 0) :
    originalZLaunchVelocity p (registeredCKLowerJet j) (physicalDeckTangent N)
      (δ * Real.sin ((n:ℝ)*(y+2*Real.pi))/n) (-δ * Real.cos ((n:ℝ)*(y+2*Real.pi))) g =
    registeredDeckRate
      (originalZLaunchVelocity p j N (δ * Real.sin ((n:ℝ)*y)/n) (-δ * Real.cos ((n:ℝ)*y)) g) := by
  rw [mul_add,Real.sin_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi]
  exact original_actual_z_launch_on_registered_deck p j N _ _ g H rank

theorem original_actual_z_source_launch_returns
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (n : ℕ) (hn : n ≠ 0) (δ y g : ℝ)
    (H : DeckLowerAdmissibility p j) (rank : (analyticCKMatrix p j N).det ≠ 0) :
    originalZLaunchVelocity p (registeredCKLowerJet j) (physicalDeckTangent N)
      (sourceZLaunch n δ (y+2*Real.pi)) (-deriv (sourceZLaunch n δ) (y+2*Real.pi)) g =
    registeredDeckRate
      (originalZLaunchVelocity p j N (sourceZLaunch n δ y) (-deriv (sourceZLaunch n δ) y) g) := by
  rw [(original_actual_source_launch_derivatives n hn δ 0 0 0 (y+2*Real.pi)).1.deriv,
    (original_actual_source_launch_derivatives n hn δ 0 0 0 y).1.deriv]
  simpa only [sourceZLaunch,neg_mul] using
    original_actual_z_harmonic_launch_returns p j N n δ y g H rank

#print axioms original_actual_z_launch_keeps_spacetime_rate
#print axioms original_actual_z_source_launch_returns
#print axioms original_actual_z_launch_on_registered_deck
#print axioms original_actual_z_harmonic_launch_returns

end SAQG.Sections.Gravity.MaterialGramConnection

