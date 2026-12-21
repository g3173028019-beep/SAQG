import Dynamics.PressureLineMoments
import Dynamics.ComplianceSeries

/-! The next-order test following share:anisotropy in §25. It uses a
joint weak-load path, held squared gap y, and true positive shifts.
This file gives uniform scalar remainders and the algebra of the ratio;
it does not postulate that a finite-circumference pressure law is
equal to the infinite-line formula. -/
noncomputable section
open Filter Set Topology
namespace SAQG.Full.Dynamics.PressureGapExpansion
open SAQG.Full.Dynamics.ComplianceCone

theorem inverse_square_second_exact (y t : ℝ) (hy : 0<y) (ht : 0≤t) :
    (y+t)⁻¹^2 = (y^2)⁻¹-2*t/y^3+3*t^2/y^4-t^3*(4*y+3*t)/(y^4*(y+t)^2) := by
  have h : y+t ≠ 0 := (by positivity : 0<y+t).ne'
  field_simp [h,hy.ne']
  ring

theorem inverse_square_remainder_bound (y t : ℝ) (hy : 0<y) (ht : 0≤t) :
    0 ≤ t^3*(4*y+3*t)/(y^4*(y+t)^2) ∧
      t^3*(4*y+3*t)/(y^4*(y+t)^2) ≤ 4*t^3/y^5 := by
  have h : 0<y+t := by positivity
  constructor
  · positivity
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have H : y*(4*y+3*t) ≤ 4*(y+t)^2 := by
      nlinarith [mul_nonneg hy.le ht,sq_nonneg t]
    exact le_of_eq_of_le (by ring)
      (le_trans (mul_le_mul_of_nonneg_left H (show 0≤t^3*y^4 by positivity)) (by ring_nf; exact le_rfl))

def scalarSeriesOne (y p q ε : ℝ) := 1/y - ε*p/y^2+ε^2*q/y^3
def scalarSeriesTwo (y p q ε : ℝ) := 1/y^2-2*ε*p/y^3+3*ε^2*q/y^4
def phaseSeries (y p q ε : ℝ) := 1/(6*y) - ε*p/(6*y^2) +
  ε^2*(2*q-p^2)/(6*y^3)
def lineSeries (y a b ε : ℝ) := 1/(6*y) - ε*(a+b)/(12*y^2) +
  ε^2*((a^2+b^2)/12+a*b/30)/y^3

/-- The division algebra through second order, leaving the complete
higher-order raw polynomial explicit rather than silently truncating it. -/
theorem phase_ratio_remainder_polynomial (y p q ε : ℝ) (hy : y≠0) :
    scalarSeriesTwo y p q ε - 6*phaseSeries y p q ε*scalarSeriesOne y p q ε =
      ε^3*(3*p*q-p^3)/y^5 - ε^4*(2*q^2-p^2*q)/y^6 := by
  unfold scalarSeriesTwo phaseSeries scalarSeriesOne
  field_simp [hy]
  ring

/-- This is the exact coefficient calculation for the actual two independent
uniform loads, once their first/second moment normalizations are inserted. -/
theorem equal_gap_shifted_line_minus_phase_polynomial (y a b ε : ℝ) (hy : y≠0) :
    lineSeries y a b ε -
      phaseSeries y ((a+b)/2) ((a^2+b^2)/3+a*b/2) ε =
    ε^2*(5*(a^2+b^2)-18*a*b)/(360*y^3) := by
  unfold lineSeries phaseSeries
  field_simp [hy]
  ring

def shiftedLineMomentRatio (y a b ε : ℝ) :=
  ((y+ε*a)⁻¹+(y+ε*b)⁻¹)/15 + (y⁻¹+(y+ε*(a+b))⁻¹)/60

theorem shifted_line_exact_remainder (y a b ε : ℝ) (hy : 0<y)
    (ha : 0≤a) (hb : 0≤b) (he : 0≤ε) :
    shiftedLineMomentRatio y a b ε - lineSeries y a b ε =
      (-(ε*a))^3/(y^3*(y+ε*a))/15 +
      (-(ε*b))^3/(y^3*(y+ε*b))/15 +
      (-(ε*(a+b)))^3/(y^3*(y+ε*(a+b)))/60 := by
  unfold shiftedLineMomentRatio lineSeries
  rw [inverse_shift_finite_series y (ε*a) hy (by positivity) 3,
      inverse_shift_finite_series y (ε*b) hy (by positivity) 3,
      inverse_shift_finite_series y (ε*(a+b)) hy (by positivity) 3]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  field_simp [hy.ne']
  <;> ring

#print axioms inverse_square_second_exact
#print axioms inverse_square_remainder_bound
#print axioms phase_ratio_remainder_polynomial
#print axioms equal_gap_shifted_line_minus_phase_polynomial
#print axioms shifted_line_exact_remainder

end SAQG.Full.Dynamics.PressureGapExpansion
