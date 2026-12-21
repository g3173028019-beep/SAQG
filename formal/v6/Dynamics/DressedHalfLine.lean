import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Static positive normal profile of §18; this does not add a propagating half-line. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Set MeasureTheory

def reciprocalNormalProfile (m z s : ℝ) : ℝ := z*Real.exp (-m*s)

theorem reciprocalNormalProfile_static_work (m : ℝ) (hm : 0<m) (z : ℝ) :
    (∫ s in Ioi (0:ℝ), (deriv (reciprocalNormalProfile m z) s)^2+
          m^2*(reciprocalNormalProfile m z s)^2) = m*z^2 := by
  have e (s : ℝ) : deriv (reciprocalNormalProfile m z) s =
      z*(Real.exp (-m*s)*(-m)) := by
    change deriv (fun x : ℝ => z*Real.exp (-m*x)) s = _
    exact (((hasDerivAt_id s).const_mul (-m)).exp.const_mul z).deriv.trans (by rw [mul_one]; rfl)
  calc
    _ = ∫ s in Ioi (0:ℝ), (2*z^2*m^2)*Real.exp ((-2*m)*s) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      dsimp only
      rw [e,reciprocalNormalProfile, mul_pow, mul_pow, mul_pow,
        ← Real.exp_natCast_mul,show (↑(2:ℕ):ℝ)*(-m*s)=(-2*m)*s by norm_num; ring]
      ring
    _ = m*z^2 := by
      rw [integral_const_mul,integral_exp_mul_Ioi (show -2*m<0 by linarith) 0]
      rw [mul_zero,Real.exp_zero]
      field_simp [hm.ne']
      <;> ring

#print axioms reciprocalNormalProfile_static_work
end SAQG.Full.Dynamics
