import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! The literal cutoff replacement is smooth through the cutoff vertex.
The difference quotient is realized as a straight-line average of the
derivative, not extended by a freely chosen endpoint value. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval
namespace SAQG.Full.Dynamics.Section30.Watson
set_option maxHeartbeats 1100000

/-- The regular divided difference of a complex-valued real function. -/
def cutoffDividedDifference (h : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t in (0:ℝ)..1, deriv h (x*t)

theorem cutoff_divided_difference_exact (h : ℝ → ℂ) (hh : ContDiff ℝ 1 h) (x : ℝ) :
    x • cutoffDividedDifference h x = h x-h 0 := by
  unfold cutoffDividedDifference
  rw [intervalIntegral.smul_integral_comp_mul_left, mul_zero,mul_one]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun y _ => hh.differentiable (by decide) y)
    ((hh.continuous_deriv le_rfl).intervalIntegrable 0 x)

theorem cutoff_divided_difference_origin (h : ℝ → ℂ) :
    cutoffDividedDifference h 0 = deriv h 0 := by
  simp [cutoffDividedDifference]

def cutoffDampedDifference (g : ℝ → ℂ) (x : ℝ) : ℂ := g x-Real.exp (-x) • g 0

def actualWatsonCutoffRemainder (g : ℝ → ℂ) : ℝ → ℂ :=
  cutoffDividedDifference (cutoffDampedDifference g)

theorem actual_watson_cutoff_remainder_relation (g : ℝ → ℂ) (hg : ContDiff ℝ 1 g) (x : ℝ) :
    (x:ℂ)*actualWatsonCutoffRemainder g x=g x-g 0*(Real.exp (-x):ℂ) := by
  have he : ContDiff ℝ 1 (fun y : ℝ => Real.exp (-y)) := Real.contDiff_exp.comp contDiff_id.neg
  have hh := cutoff_divided_difference_exact (cutoffDampedDifference g)
    (hg.sub (he.smul contDiff_const)) x
  simpa [actualWatsonCutoffRemainder,cutoffDampedDifference,Complex.real_smul,mul_comm] using hh

theorem actual_watson_cutoff_remainder_literal (g : ℝ → ℂ) (hg : ContDiff ℝ 1 g)
    (x : ℝ) (hx : x≠0) :
    actualWatsonCutoffRemainder g x=(g x-g 0*(Real.exp (-x):ℂ))/(x:ℂ) := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hx)).mpr
  rw [mul_comm]
  exact actual_watson_cutoff_remainder_relation g hg x

theorem actual_watson_cutoff_remainder_at_origin (g : ℝ → ℂ) :
    actualWatsonCutoffRemainder g 0=deriv (cutoffDampedDifference g) 0 :=
  cutoff_divided_difference_origin _

/-- Factor out the changing fractional power; differentiate only the
ordinary smooth coefficient with this exact recursive operator. -/
def watsonSmoothCoefficient (q : ℕ → ℝ) (B : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => B
  | k+1 => fun x => q k • watsonSmoothCoefficient q B k x + x • deriv (watsonSmoothCoefficient q B k) x

theorem watson_smooth_coefficient_next (q : ℕ→ℝ) (B : ℝ→ℂ) (k : ℕ) (x : ℝ) :
    watsonSmoothCoefficient q B (k+1) x=
      (q k:ℂ)*watsonSmoothCoefficient q B k x+(x:ℂ)*deriv (watsonSmoothCoefficient q B k) x := by
  rw [watsonSmoothCoefficient]
  simp only [Complex.real_smul]

#print axioms cutoff_divided_difference_exact
#print axioms cutoff_divided_difference_origin
#print axioms actual_watson_cutoff_remainder_relation
#print axioms actual_watson_cutoff_remainder_literal
#print axioms actual_watson_cutoff_remainder_at_origin
#print axioms watson_smooth_coefficient_next
end SAQG.Full.Dynamics.Section30.Watson
