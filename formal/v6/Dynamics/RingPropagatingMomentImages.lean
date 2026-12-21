import Dynamics.RingPropagatingProperTime
import Dynamics.RingKineticRapidity

/-! Exact atomic proper-time moments of every order, including the
actual integer winding distance; no numerical Bessel surrogate. -/
noncomputable section
open MeasureTheory
namespace SAQG.Full.Dynamics

theorem ring_propagating_moment_atomic_image (m l : ℝ) (j : ℕ) (w : ℤ)
    (hm : 0 < m) (hl : 0 < l) :
    (∫ t, t^j*Real.exp (-m*t-ringRadius w l t) ∂ringTime) =
      if w=0 then (j.factorial:ℝ)/m^(j+1)
      else 2*(|(w:ℝ)| *l/(2*Real.sqrt m))^(j+1)*
        windingKOrder (j+1) (|(w:ℝ)| *l*Real.sqrt m) := by
  split
  · next hw =>
      simp only [hw,ringRadius,Int.cast_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
        zero_div,sub_zero]
      exact ring_zero_winding_moment m hm j
  · next hw =>
      have hs : (|(w:ℝ)| *l)^2 = ((w:ℝ)*l)^2 := by simp [mul_pow,sq_abs]
      have hcast : (w:ℝ) ≠ 0 := by exact_mod_cast hw
      have hd : 0 < |(w:ℝ)| *l := mul_pos (abs_pos.mpr hcast) hl
      simpa only [ringRadius,hs] using kineticProper_KOrder j m (|(w:ℝ)| *l) hm hd

theorem ring_propagating_atomic_taylor_moment (m l u : ℝ) (j : ℕ) (w : ℤ)
    (hm : 0 < m) (hl : 0 < l) :
    (∫ t, ((-u*(1-u))^j/(j.factorial:ℝ))*
        (t^j*Real.exp (-m*t-ringRadius w l t)) ∂ringTime) =
      ((-u*(1-u))^j/(j.factorial:ℝ)) *
        (if w=0 then (j.factorial:ℝ)/m^(j+1)
          else 2*(|(w:ℝ)| *l/(2*Real.sqrt m))^(j+1)*
            windingKOrder (j+1) (|(w:ℝ)| *l*Real.sqrt m)) := by
  rw [integral_const_mul, ring_propagating_moment_atomic_image m l j w hm hl]

#print axioms ring_propagating_moment_atomic_image
#print axioms ring_propagating_atomic_taylor_moment
end SAQG.Full.Dynamics
