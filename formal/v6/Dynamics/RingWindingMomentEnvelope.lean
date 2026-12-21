import Dynamics.RingBessel
import Dynamics.RingSqrtScalar
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! A single integrable, summable majorant for the actual proper-time
Taylor moments at any mass above the common physical gap. -/
noncomputable section
open MeasureTheory Set
namespace SAQG.Full.Dynamics

def ringMomentEnvelopeTime (δ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  t^j*Real.exp (-(δ/2)*t)

theorem ringMomentEnvelopeTime_integrable (δ : ℝ) (j : ℕ) (hδ : 0 < δ) :
    Integrable (ringMomentEnvelopeTime δ j) ringTime := by
  have H := scaledGamma_integrable ((j+1:ℕ):ℝ) (δ/2) (by positivity) (by positivity)
  have hc : ((j+1:ℕ):ℝ)-1 = (j:ℝ) := by push_cast; ring
  unfold ringMomentEnvelopeTime
  simpa only [hc,Real.rpow_natCast,neg_mul] using H

def ringActualMomentBody (m l : ℝ) (j : ℕ) (w : ℤ) (t : ℝ) : ℝ :=
  t^j * (Real.exp (-m*t)*Real.exp (-ringRadius w l t))

theorem ring_actual_moment_envelope (m δ l : ℝ) (j : ℕ) (w : ℤ) (t : ℝ)
    (hδ : 0 < δ) (hm : δ ≤ m) (hl : 0 < l) (ht : 0 < t) :
    ‖ringActualMomentBody m l j w t‖ ≤
      ringMomentEnvelopeTime δ j t*windingEnvelope (pointRingHeat δ δ hδ le_rfl) l w := by
  have H := ringImageBody_bound (pointRingHeat m δ hδ hm) w l l t ht hl (half_lt_self hl)
  unfold ringActualMomentBody
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg ht.le _),ringMomentEnvelopeTime,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le _)
  simpa only [pointRingHeat,ringImageBody,ringHeatEnvelope,windingEnvelope,one_mul] using H

theorem ring_actual_moment_integrable (m δ l : ℝ) (j : ℕ) (w : ℤ)
    (hδ : 0 < δ) (hm : δ ≤ m) (hl : 0 < l) :
    Integrable (ringActualMomentBody m l j w) ringTime := by
  apply ((ringMomentEnvelopeTime_integrable δ j hδ).mul_const
      (windingEnvelope (pointRingHeat δ δ hδ le_rfl) l w)).mono'
  · unfold ringActualMomentBody ringRadius
    fun_prop
  · filter_upwards [ringTime_ae] with t ht
    exact ring_actual_moment_envelope _ _ _ _ _ _ hδ hm hl ht

#print axioms ringMomentEnvelopeTime_integrable
#print axioms ring_actual_moment_envelope
#print axioms ring_actual_moment_integrable
end SAQG.Full.Dynamics
