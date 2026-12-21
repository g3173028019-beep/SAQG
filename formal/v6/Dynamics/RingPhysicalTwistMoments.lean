import Dynamics.RingWindingMomentEnvelope
import Dynamics.RingWindingMomentOrder
import Dynamics.RingPairBaseLaw
import Dynamics.RingHarmonicLimit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Actual proper-time integrands for the uniform fraction on the finite ring.
The bounded squared mass difference controls every unsigned moment by the same
summable winding envelope. -/
noncomputable section
open MeasureTheory Set
namespace SAQG.Full.Dynamics

def ringPhysicalTwistMoment (l A B u t : ℝ) (w : ℕ) (k : ℕ) : ℝ :=
  ringTrialWindingMoment (Real.exp (-t * mixedWindingMass A B u))
    (t*(B-A)) l t (w:ℝ) k

theorem ring_physical_twist_moment_nonneg (l A B u t : ℝ) (w k : ℕ) :
    0 ≤ ringPhysicalTwistMoment l A B u t w k := by
  unfold ringPhysicalTwistMoment ringTrialWindingMoment
  rw [pow_mul]
  positivity

theorem ring_physical_twist_moment_pos (l A B u t : ℝ) (w k : ℕ)
    (hw : 0 < w) (ht : 0 < t) (hAB : A ≠ B) :
    0 < ringPhysicalTwistMoment l A B u t w k := by
  unfold ringPhysicalTwistMoment ringTrialWindingMoment
  rw [pow_mul]
  refine mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (pow_pos (sq_pos_of_ne_zero ?_) _)
  exact div_ne_zero (mul_ne_zero ht.ne' (sub_ne_zero.mpr hAB.symm)) (by positivity)

set_option maxHeartbeats 950000 in
theorem ring_physical_twist_moment_envelope (l A B u t δ C : ℝ) (w k : ℕ)
    (hw : 0 < w) (ht : 0 < t) (hl : 0 < l) (hδ : 0 < δ)
    (hu : u ∈ Icc (0:ℝ) 1) (hA : δ ≤ A) (hB : δ ≤ B)
    (hC : |B-A| ≤ C) :
    ‖ringPhysicalTwistMoment l A B u t w k‖ ≤
      (C/(2*Real.pi))^(2*k) *
        (ringMomentEnvelopeTime δ (2*k) t *
          windingEnvelope (pointRingHeat δ δ hδ le_rfl) l (w:ℤ)) := by
  have hm : δ ≤ mixedWindingMass A B u := by
    unfold mixedWindingMass
    nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hB),
      mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hA)]
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hD : |(B-A)/(2*Real.pi*(w:ℝ))| ≤ C/(2*Real.pi) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi*(w:ℝ))]
    have hC₀ : 0 ≤ C := (abs_nonneg _).trans hC
    exact (div_le_div_of_nonneg_right hC (by positivity)).trans
      (div_le_div_of_nonneg_left hC₀ (by positivity) (by nlinarith [Real.pi_pos]))
  have hE := ring_actual_moment_envelope (mixedWindingMass A B u) δ l (2*k) (w:ℤ) t hδ hm hl ht
  have he : ringPhysicalTwistMoment l A B u t w k =
      |(B-A)/(2*Real.pi*(w:ℝ))|^(2*k) *
        ringActualMomentBody (mixedWindingMass A B u) l (2*k) (w:ℤ) t := by
    unfold ringPhysicalTwistMoment ringTrialWindingMoment ringActualMomentBody ringRadius
    push_cast
    rw [show -(↑w*l)^2/(4*t) = -((↑w*l)^2/(4*t)) by ring,
      show t*(B-A)/(2*Real.pi*(w:ℝ)) = t*((B-A)/(2*Real.pi*(w:ℝ))) by ring,
      mul_pow t ((B-A)/(2*Real.pi*(w:ℝ))) (2*k),
      show |(B-A)/(2*Real.pi*(w:ℝ))|^(2*k) = ((B-A)/(2*Real.pi*(w:ℝ)))^(2*k) by
        simp only [pow_mul,sq_abs],
      show -t * mixedWindingMass A B u = -mixedWindingMass A B u * t by ring]
    ring
  rw [he,norm_mul,Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hD _) hE (norm_nonneg _)
    (pow_nonneg ((abs_nonneg _).trans hD) _)

theorem ring_physical_twist_pointwise_order (l A B u t : ℝ) (w₀ w k : ℕ)
    (hw₀ : 0 < w₀) (hw : w₀ ≤ w) (ht : 0 < t) :
    ringPhysicalTwistMoment l A B u t w k ≤
      ((w₀:ℝ)/(w:ℝ))^(2*k) * ringPhysicalTwistMoment l A B u t w₀ k :=
  ring_winding_moment_pointwise _ _ _ _ _ _ _ (Real.exp_pos _).le ht
    (by exact_mod_cast hw₀) (by exact_mod_cast hw)

#print axioms ring_physical_twist_moment_nonneg
#print axioms ring_physical_twist_moment_pos
#print axioms ring_physical_twist_moment_envelope
#print axioms ring_physical_twist_pointwise_order
end SAQG.Full.Dynamics
