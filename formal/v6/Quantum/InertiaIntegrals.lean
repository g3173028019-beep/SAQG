import Quantum.Guide
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact diagonal scalar and Majorana inertia coefficients from their
kernels; the off-diagonal normalization remains the source bubble law. -/

open MeasureTheory
open scoped Interval
namespace SAQG.Quantum

private theorem integrate_u_one_sub :
    (∫ u : ℝ in 0..1, u*(1-u)) = 1/6 := by
  have h1 : IntervalIntegrable (fun u : ℝ => u) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u : ℝ => u^2) volume 0 1 :=
    (continuous_id.pow _).intervalIntegrable _ _
  calc
    _ = ∫ u : ℝ in 0..1, u-u^2 := by congr 1; funext u; ring
    _ = _ := by
      rw [intervalIntegral.integral_sub h1 h2, integral_id, integral_pow]
      norm_num

private theorem integrate_two_u_sub_one :
    (∫ u : ℝ in 0..1, (2*u-1)^2) = 1/3 := by
  have h1 : IntervalIntegrable (fun u : ℝ => 4*u) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u : ℝ => 4*u^2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  calc
    _ = ∫ u : ℝ in 0..1, (4*u^2-4*u)+1 := by congr 1; funext u; ring
    _ = _ := by
      rw [intervalIntegral.integral_add (h2.sub h1) h3,
        intervalIntegral.integral_sub h2 h1, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_id, integral_pow]
      norm_num

theorem normal_guide_scalar_diagonal (d A hbar pi : ℝ) (hd : d ≠ 0) (hp : pi ≠ 0) :
    hbar/(8*pi)*(∫ u : ℝ in 0..1, scalarInertiaKernel d d A u) =
      hbar*(2*d*A)^2/(48*pi*(d^2)^2) := by
  have hl : (fun u : ℝ => scalarInertiaKernel d d A u) =
      fun u => (4*(A/d)^2)*(u*(1-u)) := by
    funext u
    unfold scalarInertiaKernel massInterpolation
    rw [show u*d^2+(1-u)*d^2=d^2 by ring]
    field_simp
    ring
  rw [hl,intervalIntegral.integral_const_mul,integrate_u_one_sub]
  field_simp
  ring

theorem normal_guide_majorana_diagonal (d A hbar pi : ℝ) (hd : d ≠ 0) (hp : pi ≠ 0) :
    hbar/(8*pi)*(∫ u : ℝ in 0..1, majoranaInertiaKernel d d A u) =
      hbar*(2*d*A)^2/(96*pi*(d^2)^2) := by
  simp_rw [majorana_diagonal_kernel d A _ hd]
  rw [intervalIntegral.integral_const_mul,integrate_two_u_sub_one]
  field_simp
  ring

end SAQG.Quantum
