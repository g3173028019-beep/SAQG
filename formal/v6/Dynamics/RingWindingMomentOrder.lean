import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Pointwise and integrated tail order for the manuscript's winding
moments: the Gaussian suppresses higher windings independently of
which finite spectral port or exposure is integrated. -/
noncomputable section
open MeasureTheory
namespace SAQG.Full.Dynamics

def ringTrialWindingMoment (A d l t w : ℝ) (k : ℕ) : ℝ :=
  A * Real.exp (-(w*l)^2/(4*t)) * (d/(2*Real.pi*w))^(2*k)

set_option maxHeartbeats 900000 in
theorem ring_winding_moment_pointwise (A d l t w₀ w : ℝ) (k : ℕ)
    (hA : 0 ≤ A) (ht : 0 < t) (hw₀ : 0 < w₀) (hw : w₀ ≤ w) :
    ringTrialWindingMoment A d l t w k ≤
      (w₀/w)^(2*k) * ringTrialWindingMoment A d l t w₀ k := by
  have hw' : 0 < w := hw₀.trans_le hw
  have e : d/(2*Real.pi*w) = (w₀/w)*(d/(2*Real.pi*w₀)) := by
    field_simp [Real.pi_ne_zero,hw₀.ne',hw'.ne']
  have hab : (w₀*l)^2 ≤ (w*l)^2 := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw₀.le hw 2) (sq_nonneg l)
  have hG : Real.exp (-(w*l)^2/(4*t)) ≤ Real.exp (-(w₀*l)^2/(4*t)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hab) (by positivity))
  have hh (x : ℝ) : 0 ≤ x^(2*k) := by rw [pow_mul]; positivity
  have he : (d/(2*Real.pi*w))^(2*k) =
      (w₀/w)^(2*k)*(d/(2*Real.pi*w₀))^(2*k) := by rw [e,mul_pow]
  unfold ringTrialWindingMoment
  rw [he]
  calc
    _ ≤ A * Real.exp (-(w₀*l)^2/(4*t)) *
        ((w₀/w)^(2*k)*(d/(2*Real.pi*w₀))^(2*k)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hA)
        (mul_nonneg (hh _) (hh _))
    _ = _ := by ac_rfl

theorem ring_winding_moment_integrated {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A d t : X → ℝ) (l w₀ w : ℝ) (k : ℕ)
    (hA : ∀ᵐ x ∂μ, 0 ≤ A x) (ht : ∀ᵐ x ∂μ, 0 < t x)
    (hw₀ : 0 < w₀) (hw : w₀ ≤ w)
    (hi₀ : Integrable (fun x => ringTrialWindingMoment (A x) (d x) l (t x) w₀ k) μ)
    (hi : Integrable (fun x => ringTrialWindingMoment (A x) (d x) l (t x) w k) μ) :
    (∫ x, ringTrialWindingMoment (A x) (d x) l (t x) w k ∂μ) ≤
      (w₀/w)^(2*k)*(∫ x, ringTrialWindingMoment (A x) (d x) l (t x) w₀ k ∂μ) := by
  rw [← integral_const_mul]
  apply integral_mono_ae hi (hi₀.const_mul _)
  filter_upwards [hA,ht] with x hx hy
  exact ring_winding_moment_pointwise _ _ _ _ _ _ _ hx hy hw₀ hw

#print axioms ring_winding_moment_pointwise
#print axioms ring_winding_moment_integrated
end SAQG.Full.Dynamics
