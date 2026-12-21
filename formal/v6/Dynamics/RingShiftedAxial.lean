import Dynamics.RingShiftedTheta
import Dynamics.RingFiniteProbe

/-! Reinstates the physical length and integer momentum of the exact
completed denominator in the shifted theta identity. -/
noncomputable section
open SAQG.Causal
namespace SAQG.Full.Dynamics

theorem actual_axial_feynman_theta (θ l t u : ℝ) (h : ℤ) (hl : 0 < l) (ht : 0 < t) :
    (∑' n : ℤ, Real.exp (-t*(ringMomentum θ l n+u*probeMomentum l h)^2))
      = (l/(2*Real.sqrt (Real.pi*t))) *
        (∑' w : ℤ, Real.exp (-((w:ℝ)*l)^2/(4*t)) *
          Real.cos ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*u)) := by
  let a : ℝ := 4*Real.pi*t/l^2
  let s : ℝ := θ/(2*Real.pi)+u*(h:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have H := ring_shifted_gaussian_theta a s ha
  have hL (n : ℤ) : -Real.pi*a*((n:ℝ)+s)^2 =
      -t*(ringMomentum θ l n+u*probeMomentum l h)^2 := by
    unfold a s ringMomentum probeMomentum
    field_simp [hl.ne', Real.pi_ne_zero]
    ring
  have hG (w : ℤ) : -Real.pi/a*(w:ℝ)^2 = -((w:ℝ)*l)^2/(4*t) := by
    unfold a
    field_simp [ht.ne', hl.ne', Real.pi_ne_zero]
  have hP (w : ℤ) : 2*Real.pi*(w:ℝ)*s = (w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*u := by
    unfold s
    push_cast
    field_simp [Real.pi_ne_zero]
  have hh : Real.sqrt a = 2*Real.sqrt (Real.pi*t)/l := by
    have H' : a = (2*Real.sqrt (Real.pi*t)/l)^2 := by
      unfold a
      rw [div_pow,mul_pow,Real.sq_sqrt (mul_nonneg Real.pi_pos.le ht.le)]
      ring
    rw [H',Real.sqrt_sq_eq_abs,abs_of_pos (by positivity : 0 < 2*Real.sqrt (Real.pi*t)/l)]
  have hC : 1/Real.sqrt a = l/(2*Real.sqrt (Real.pi*t)) := by rw [hh,one_div_div]
  simpa only [hL,hG,hP,hC] using H

theorem actual_axial_pair_heat_images (θ l t p A B u : ℝ) (h : ℤ)
    (hl : 0 < l) (ht : 0 < t) :
    let mass := mix u A B+parameterFraction u*(p^2+probeMomentum l h^2)
    (∑' n : ℤ, Real.exp (-t*linePairDenominator
        (ringMomentum θ l n^2+A) (ringMomentum θ l (n+h)^2+B) p u))
      = (l/(2*Real.sqrt (Real.pi*t))) *
        (∑' w : ℤ, Real.exp (-t*mass-((w:ℝ)*l)^2/(4*t)) *
          Real.cos ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*u)) := by
  intro mass
  have e (n : ℤ) : Real.exp (-t*linePairDenominator
        (ringMomentum θ l n^2+A) (ringMomentum θ l (n+h)^2+B) p u) =
      Real.exp (-t*mass)*Real.exp (-t*(ringMomentum θ l n+u*probeMomentum l h)^2) := by
    rw [← Real.exp_add,finiteRing_pairDenominator_completed]
    unfold mass
    congr 1
    ring
  rw [show (∑' n : ℤ, Real.exp (-t*linePairDenominator
        (ringMomentum θ l n^2+A) (ringMomentum θ l (n+h)^2+B) p u)) =
      (∑' n : ℤ, Real.exp (-t*mass)*Real.exp (-t*(ringMomentum θ l n+u*probeMomentum l h)^2))
        from tsum_congr e, tsum_mul_left, actual_axial_feynman_theta θ l t u h hl ht]
  rw [mul_left_comm]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro w
  rw [show -t*mass-((w:ℝ)*l)^2/(4*t) =
    -t*mass+(-((w:ℝ)*l)^2/(4*t)) by ring,Real.exp_add]
  ring

#print axioms actual_axial_feynman_theta
#print axioms actual_axial_pair_heat_images
end SAQG.Full.Dynamics
