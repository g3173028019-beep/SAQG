import Gravity.MaterialCKEarlyForcingDeck

/-! The genuine z and x ordinary solved accelerations transport on the
literal angular seam. Full-rank on one side forces full-rank on the
other, by the invertible actual four-direction sign flip. No blanket
assumption of a preexisting smooth solution is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialExterior (originalRegisteredOffsetTwist original_registered_offset_twist_involutive)

private theorem native_inverse_deck {M D : Matrix (Fin 13) (Fin 13) ℝ}
    (h : ∀ w : FieldOffsets, D *ᵥ originalRegisteredOffsetTwist w=M *ᵥ w)
    (hd : M.det≠0) (r : Fin 13→ℝ) :
    D⁻¹ *ᵥ r=originalRegisteredOffsetTwist (M⁻¹ *ᵥ r) := by
  have hM : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
  have hD : Function.Injective D.mulVec := by
    intro a b eq
    change D *ᵥ a=D *ᵥ b at eq
    have hM' : M *ᵥ originalRegisteredOffsetTwist a=M *ᵥ originalRegisteredOffsetTwist b := by
      rw [←h (originalRegisteredOffsetTwist a),←h (originalRegisteredOffsetTwist b),
        original_registered_offset_twist_involutive,original_registered_offset_twist_involutive,eq]
    rw [←original_registered_offset_twist_involutive a,←original_registered_offset_twist_involutive b,hM hM']
  have hdet := D.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hD)
  apply hD
  rw [h,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv D hdet,
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hd)]

private theorem ordinary_spatial_return (p : ChartParameters) (j : LowerCKJet) (s : Fin 3)
    (h : ActualConnectionDeckNeighborhood p (j.point,j.spatialRate s)) (a : FieldOffsets) :
    spatialStageOrdinaryAcceleration p (registeredCKLowerJet j) s (originalRegisteredOffsetTwist a)=
      registeredDeckRate (spatialStageOrdinaryAcceleration p j s a) := by
  have hG := (original_actual_CK_connection_and_derivative_deck p (j.point,j.spatialRate s) 0 h).1
  change decodedConnectionCorrection p (registeredDeck j.point) (registeredDeckRate (j.spatialRate s))=
    registeredDeckRate (decodedConnectionCorrection p j.point (j.spatialRate s)) at hG
  change offsetDirection (originalRegisteredOffsetTwist a) -
      decodedConnectionCorrection p (registeredDeck j.point) (registeredDeckRate (j.spatialRate s))=
    registeredDeckRate (offsetDirection a-decodedConnectionCorrection p j.point (j.spatialRate s))
  rw [hG]
  change literalDeckRateCLM (offsetDirection a)-literalDeckRateCLM
      (decodedConnectionCorrection p j.point (j.spatialRate s))=
    literalDeckRateCLM (offsetDirection a-decodedConnectionCorrection p j.point (j.spatialRate s))
  rw [map_sub]

theorem original_actual_early_Z_X_ordinary_solve_deck
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (g : SpatialStageForcing)
    (cZ : Fin 8→ℝ) (cX : Fin 5→ℝ) (h : DeckLowerAdmissibility p j)
    (hz : ActualConnectionDeckNeighborhood p (j.point,j.spatialRate 0))
    (hx : ActualConnectionDeckNeighborhood p (j.point,j.spatialRate 1))
    (hd : (analyticCKMatrix p j N).det≠0) :
    spatialStageOrdinaryAcceleration p (registeredCKLowerJet j) 0
        (zStageCovariantCoordinates p (registeredCKLowerJet j) g (physicalDeckTangent N) cZ)=
      registeredDeckRate (spatialStageOrdinaryAcceleration p j 0 (zStageCovariantCoordinates p j g N cZ)) ∧
    spatialStageOrdinaryAcceleration p (registeredCKLowerJet j) 1
        (xStageCovariantCoordinates p (registeredCKLowerJet j) g (physicalDeckTangent N) cX)=
      registeredDeckRate (spatialStageOrdinaryAcceleration p j 1 (xStageCovariantCoordinates p j g N cX)) := by
  have hF := original_actual_early_full_forcing_deck p j h g hz hx
  have hD := original_spatial_stage_completions_nonsingular p j N hd
  have hZ : zStageCovariantCoordinates p (registeredCKLowerJet j) g (physicalDeckTangent N) cZ=
      originalRegisteredOffsetTwist (zStageCovariantCoordinates p j g N cZ) := by
    unfold zStageCovariantCoordinates
    rw [hF.1]
    exact native_inverse_deck (fun w=>(original_actual_early_completed_z_x_deck p j N w h).1) hD.1 _
  have hX : xStageCovariantCoordinates p (registeredCKLowerJet j) g (physicalDeckTangent N) cX=
      originalRegisteredOffsetTwist (xStageCovariantCoordinates p j g N cX) := by
    unfold xStageCovariantCoordinates
    rw [hF.2]
    exact native_inverse_deck (fun w=>(original_actual_early_completed_z_x_deck p j N w h).2) hD.2 _
  constructor
  · rw [hZ,ordinary_spatial_return p j 0 hz]
  · rw [hX,ordinary_spatial_return p j 1 hx]

#print axioms original_actual_early_Z_X_ordinary_solve_deck
end SAQG.Sections.Gravity.MaterialGramConnection
