import Dynamics.PressureShareReadings
import Dynamics.PressureShareRigidExposure
import Dynamics.PressureUniformShift

/-! Source-exact final calibrations using the original measured line
and the evaluated original phase rectangle. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open Set MeasureTheory Filter PressureLineMoments PressureGapExpansion
open scoped Topology

def noResolvedPressure : PositiveShearMeasure where
  mu := 0
  finite := inferInstance
  minGap := 1
  gap_pos := by norm_num
  gap := by simp

structure PressureLevel where
  scalar₁ : ℝ
  scalar₂ : ℝ
  majorana₁ : ℝ
  majorana₂ : ℝ
  ps₁ : 0<scalar₁
  ps₂ : 0<scalar₂
  pm₁ : 0<majorana₁
  pm₂ : 0<majorana₂

def PressureLevel.measure (p : PressureLevel) : PositiveShearMeasure :=
  actualQuartetPressureLine p.scalar₁ p.scalar₂ p.majorana₁ p.majorana₂
    p.ps₁ p.ps₂ p.pm₁ p.pm₂

def measuredPressureLevels (ps : List PressureLevel) : PositiveShearMeasure :=
  ps.foldr (fun p P => pressureMeasureSum p.measure P) noResolvedPressure

theorem complete_measured_pressure_level_count (ps : List PressureLevel) :
    (measuredPressureLevels ps).mu.real univ=(ps.length:ℝ)/(4*Real.pi) := by
  induction ps with
  | nil => simp [measuredPressureLevels,noResolvedPressure]
  | cons p ps IH =>
    change (pressureMeasureSum p.measure (measuredPressureLevels ps)).mu.real univ=_
    have HP : p.measure.mu.real univ=1/(4*Real.pi) :=
      (actual_quartet_line_weights p.scalar₁ p.scalar₂ p.majorana₁ p.majorana₂
        p.ps₁ p.ps₂ p.pm₁ p.pm₂).1
    rw [(pressure_measure_sum_moments _ _).1,IH,HP]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem original_quiet_screen_complete_level_fraction
    (ps : List PressureLevel) (F J Kh n : ℝ) (hF : 0<F) (hJ : 0<J)
    (hScreen : n*J=2*F*Kh) :
    n*(measuredPressureLevels ps).mu.real univ/(3*F)=
      (ps.length:ℝ)*Kh/(6*Real.pi*J) :=
  (same_quiet_screen_share_fraction F J Kh n _ ps.length hF hJ hScreen
    (complete_measured_pressure_level_count ps)).2

theorem actual_joint_weak_loading_pressure_discrepancy (y a b : ℝ)
    (hy : 0<y) (ha : 0<a) (hb : 0<b) (hsmall : a+b≤y/4) :
    let L := actualShiftedQuartetPressureLine y a b hy ha.le hb.le
    let R := Section16SpacelikeTaylor.averagedResponse (actualRigidRectangleGap y a b)
    |(∫ s,s⁻¹ ∂L.mu)/L.mu.real univ - (-deriv R 0/R 0) -
      (5*(a^2+b^2)-18*a*b)/(360*y^3)| ≤ 9*(a+b)^3/y^4 := by
  intro L R
  have W := actual_shifted_quartet_measure_moments y a b hy ha.le hb.le
  have P := actual_rigid_phase_measured_moment_ratio y a b hy ha hb
  rw [show L.mu.real univ=_ from W.1, show (∫ s,s⁻¹ ∂L.mu)=_ from W.2,
    show -deriv R 0/R 0=_ from P.2.2]
  exact actual_cut_integral_weak_loading_cubic_bound y a b hy ha.le hb.le hsmall

/-- An explicit open small-load branch where the first unfitted signal
is nonzero, despite the exact unloaded spectral degeneracy. -/
theorem actual_equal_small_shifts_line_phase_strict (y t : ℝ) (hy : 0<y)
    (ht : 0<t) (hsmall : t<y/3240) :
    let L := actualShiftedQuartetPressureLine y t t hy ht.le ht.le
    let R := Section16SpacelikeTaylor.averagedResponse (actualRigidRectangleGap y t t)
    (∫ s,s⁻¹ ∂L.mu)/L.mu.real univ < -deriv R 0/R 0 := by
  intro L R
  have ht' : 3240*t<y := by linarith
  have ht'' : t+t≤y/4 := by linarith
  have e := actual_joint_weak_loading_pressure_discrepancy y t t hy ht ht ht''
  let Q := (∫ s,s⁻¹ ∂L.mu)/L.mu.real univ - (-deriv R 0/R 0)
  change |Q-(5*(t^2+t^2)-18*t*t)/(360*y^3)|≤9*(t+t)^3/y^4 at e
  have hc : (5*(t^2+t^2)-18*t*t)/(360*y^3)= -(t^2/(45*y^3)) := by
    field_simp [hy.ne']
    <;> ring
  rw [hc] at e
  have hbound : 9*(t+t)^3/y^4<t^2/(45*y^3) := by
    calc
      _=(3240*t)*t^2/(45*y^4) := by field_simp [hy.ne']; ring
      _<y*t^2/(45*y^4) := div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right ht' (sq_pos_of_pos ht)) (by positivity)
      _=_ := by field_simp [hy.ne']
  have hQ : Q<0 := by linarith [(le_abs_self (Q- -(t^2/(45*y^3)))).trans e]
  exact sub_neg.mp hQ

#print axioms original_quiet_screen_complete_level_fraction
#print axioms actual_joint_weak_loading_pressure_discrepancy
#print axioms actual_equal_small_shifts_line_phase_strict
end SAQG.Full.Dynamics.PressureShare
