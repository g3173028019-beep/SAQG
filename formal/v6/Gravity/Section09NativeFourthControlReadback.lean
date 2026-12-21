import Gravity.MaterialActualFourthJetControl
import CK.ActualTemporalQuadraticControls

/-! The projected tangent used in the curl row is the physical derivative
of the same native offset that the actual CK forcing applies, in the
correct fixed chart. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCurl SAQG.Sections.Gravity.QuietAnalyticChart
open Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

def originalNativeFourthTangent (p : ChartParameters) (j : LowerCKJet) (N : Tangent) :
    RingControls→ₗ[ℝ]Tangent :=
  (offsetTangentLinear p j.point).comp (actualFourthJetDecoder p j N)

theorem original_actual_temporal_control_native_tangent_readback
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (τ : RingControls) :
    originalNativeFourthTangent p j N τ=
      actualChartVelocity p j.point (actualTemporalControlRate p j N (τ 0,τ 1)) := by
  rfl

theorem original_actual_temporal_control_has_zero_prior_gram
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (τ : RingControls)
    (nd : (analyticCKMatrix p j N).det≠0) :
    lowerGramLeft p j (originalNativeFourthTangent p j N τ)=0 := by
  funext k
  have read := original_actual_fourth_jet_has_prescribed_readings p j N nd τ
  have e := congrFun read (Fin.castAdd 3 k)
  rw [actual_CK_map_entries] at e
  change lowerGramLeft p j (actualChartVelocity p j.point (offsetDirection (actualFourthJetDecoder p j N τ))) k=0
  simpa only [Fin.addCases_left,Pi.zero_apply] using e

#print axioms original_actual_temporal_control_native_tangent_readback
#print axioms original_actual_temporal_control_has_zero_prior_gram
end
end SAQG.Sections.Gravity.MaterialGramConnection
