import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! A real, classical Green operator for −d²+k² on bounded continuous
functions, including exact exponential-tail estimates. This is the
diagonal part of the actual periodic DD† inverse, not an assumed solver. -/
open MeasureTheory Set
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

abbrev BoundedRealLine := BoundedContinuousFunction ℝ ℝ

def circleGreenLeft (k : ℝ) (f : BoundedRealLine) (x : ℝ) : ℝ :=
  ∫ y in Iic x, Real.exp (k*y)*f y

def circleGreenRight (k : ℝ) (f : BoundedRealLine) (x : ℝ) : ℝ :=
  ∫ y in Ioi x, Real.exp (-k*y)*f y

def circleGreenValue (k : ℝ) (f : BoundedRealLine) (x : ℝ) : ℝ :=
  (Real.exp (-k*x)*circleGreenLeft k f x+Real.exp (k*x)*circleGreenRight k f x)/(2*k)

theorem weighted_left_integrable (k : ℝ) (hk : 0<k) (f : BoundedRealLine) (x : ℝ) :
    IntegrableOn (fun y : ℝ => Real.exp (k*y)*f y) (Iic x) := by
  refine ((integrableOn_exp_mul_Iic hk x).mul_const ‖f‖).mono'
    ((by fun_prop : Continuous (fun y : ℝ => Real.exp (k*y)*f y)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (Real.exp_pos _).le

theorem weighted_right_integrable (k : ℝ) (hk : 0<k) (f : BoundedRealLine) (x : ℝ) :
    IntegrableOn (fun y : ℝ => Real.exp (-k*y)*f y) (Ioi x) := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) x).mul_const ‖f‖).mono'
    ((by fun_prop : Continuous (fun y : ℝ => Real.exp (-k*y)*f y)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (Real.exp_pos _).le

theorem left_derivative (k : ℝ) (hk : 0<k) (f : BoundedRealLine) (x : ℝ) :
    HasDerivAt (circleGreenLeft k f) (Real.exp (k*x)*f x) x := by
  let g := fun y : ℝ => Real.exp (k*y)*f y
  have C : Continuous g := by unfold g; fun_prop
  have E : circleGreenLeft k f = (fun y => circleGreenLeft k f 0+∫ t in (0:ℝ)..y,g t) := by
    funext y
    unfold circleGreenLeft
    rw [← intervalIntegral.integral_Iic_sub_Iic (weighted_left_integrable k hk f 0)
      (weighted_left_integrable k hk f y)]
    ring
  rw [E]
  exact (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 x)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).const_add (circleGreenLeft k f 0)

theorem right_derivative (k : ℝ) (hk : 0<k) (f : BoundedRealLine) (x : ℝ) :
    HasDerivAt (circleGreenRight k f) (-(Real.exp (-k*x)*f x)) x := by
  let g := fun y : ℝ => Real.exp (-k*y)*f y
  have C : Continuous g := by unfold g; fun_prop
  have E : circleGreenRight k f = (fun y => circleGreenRight k f 0-∫ t in (0:ℝ)..y,g t) := by
    funext y
    unfold circleGreenRight
    rw [← intervalIntegral.integral_Ioi_sub_Ioi'
      (weighted_right_integrable k hk f 0) (weighted_right_integrable k hk f y)]
    ring
  rw [E]
  exact (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 x)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).const_sub (circleGreenRight k f 0)

theorem greenValue_first (k : ℝ) (hk : 0<k) (f : BoundedRealLine) (x : ℝ) :
    HasDerivAt (circleGreenValue k f)
      ((-k*Real.exp (-k*x)*circleGreenLeft k f x +
         k*Real.exp (k*x)*circleGreenRight k f x)/(2*k)) x := by
  have h₁ := ((hasDerivAt_id x).const_mul (-k)).exp.mul (left_derivative k hk f x)
  have h₂ := ((hasDerivAt_id x).const_mul k).exp.mul (right_derivative k hk f x)
  have D := (h₁.add h₂).div_const (2*k)
  refine D.congr_deriv ?_
  simp only [id_eq,mul_one]
  rw [show Real.exp (-k*x)* (Real.exp (k*x)*f x)=f x by
        rw [← mul_assoc,← Real.exp_add,show -k*x+k*x=0 by ring,Real.exp_zero,one_mul],
    show Real.exp (k*x)* -(Real.exp (-k*x)*f x) = -f x by
        rw [mul_neg,← mul_assoc,← Real.exp_add,show k*x+ -k*x=0 by ring,Real.exp_zero,one_mul]]
  ring

theorem original_green_inverts_constant_positive_circle_operator (k : ℝ) (hk : 0<k)
    (f : BoundedRealLine) (x : ℝ) :
    -deriv (deriv (circleGreenValue k f)) x+k^2*circleGreenValue k f x=f x := by
  have E : deriv (circleGreenValue k f) = fun t =>
      (-k*Real.exp (-k*t)*circleGreenLeft k f t + k*Real.exp (k*t)*circleGreenRight k f t)/(2*k) :=
    funext fun t => (greenValue_first k hk f t).deriv
  have h₁ := (((hasDerivAt_id x).const_mul (-k)).exp.const_mul (-k)).mul (left_derivative k hk f x)
  have h₂ := (((hasDerivAt_id x).const_mul k).exp.const_mul k).mul (right_derivative k hk f x)
  have D := ((h₁.add h₂).div_const (2*k)).deriv
  change deriv (fun t => (-k*Real.exp (-k*t)*circleGreenLeft k f t +
         k*Real.exp (k*t)*circleGreenRight k f t)/(2*k)) x = _ at D
  rw [E,D]
  simp only [id_eq,mul_one]
  have H : Real.exp (-k*x)*Real.exp (k*x)=1 := by
    rw [← Real.exp_add,show -k*x+k*x=0 by ring,Real.exp_zero]
  unfold circleGreenValue
  field_simp
  simp only [neg_mul] at *
  linear_combination 2*f x * H

theorem original_green_sup_norm_bound (k : ℝ) (hk : 0<k) (f : BoundedRealLine) (x : ℝ) :
    ‖circleGreenValue k f x‖ ≤ ‖f‖/k^2 := by
  have hL : ‖circleGreenLeft k f x‖ ≤ Real.exp (k*x)/k*‖f‖ := by
    unfold circleGreenLeft
    calc
      _ ≤ ∫ y in Iic x, ‖Real.exp (k*y)*f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Iic x, Real.exp (k*y)*‖f‖ :=
        integral_mono (weighted_left_integrable k hk f x).norm
          ((integrableOn_exp_mul_Iic hk x).mul_const _) (fun y => by
          rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (Real.exp_pos _).le)
      _ = _ := by rw [integral_mul_const, integral_exp_mul_Iic hk]
  have hR : ‖circleGreenRight k f x‖ ≤ Real.exp (-k*x)/k*‖f‖ := by
    unfold circleGreenRight
    calc
      _ ≤ ∫ y in Ioi x, ‖Real.exp (-k*y)*f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioi x, Real.exp (-k*y)*‖f‖ :=
        integral_mono (weighted_right_integrable k hk f x).norm
          ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) x).mul_const _) (fun y => by
          rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (Real.exp_pos _).le)
      _ = _ := by rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hk)]; ring
  have H : Real.exp (-k*x)*Real.exp (k*x)=1 := by
    rw [← Real.exp_add,show -k*x+k*x=0 by ring,Real.exp_zero]
  unfold circleGreenValue
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0≤2*k)]
  rw [show ‖f‖/k^2=(2*‖f‖/k)/(2*k) by field_simp]
  apply (div_le_div_iff_of_pos_right (by positivity : 0<2*k)).2
  have T := norm_add_le (Real.exp (-k*x)*circleGreenLeft k f x)
    (Real.exp (k*x)*circleGreenRight k f x)
  simp only [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at T
  refine T.trans ((add_le_add (mul_le_mul_of_nonneg_left hL (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le)).trans_eq ?_)
  field_simp
  simp only [neg_mul] at H
  linear_combination 2*‖f‖ * H

def circleGreen (k : ℝ) (hk : 0<k) (f : BoundedRealLine) : BoundedRealLine :=
  BoundedContinuousFunction.ofNormedAddCommGroup (circleGreenValue k f)
    ((show Differentiable ℝ (circleGreenValue k f) from
      fun x => (greenValue_first k hk f x).differentiableAt).continuous)
    (‖f‖/k^2) (original_green_sup_norm_bound k hk f)

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.original_green_inverts_constant_positive_circle_operator
#print axioms SAQG.Sections.Gravity.Section11.original_green_sup_norm_bound
#print axioms SAQG.Sections.Gravity.Section11.circleGreen
