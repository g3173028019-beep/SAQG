import Gravity.Section11ResolvedRows
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Original §11.1, circle differential DD† on the physical rotating
row, not a smooth replacement of the finite Dy. The turn rate is derived
from the derivative of the normalized row without assuming a global angle
lift (which cannot be periodic if its winding is nonzero). -/
open Matrix
open scoped Matrix
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
noncomputable section

def circleRadiusSq (ε δ n y : ℝ) : ℝ :=
  (rotatingP ε δ n y 0)^2+(rotatingP ε δ n y 1)^2

def circleRadius (ε δ n y : ℝ) : ℝ := Real.sqrt (circleRadiusSq ε δ n y)

def circleTurningRate (ε δ n y : ℝ) : ℝ :=
  n*ε*δ/(ε^2*Real.cos (n*y)^2+δ^2*Real.sin (n*y)^2)

private theorem rotating_denominator_pos (ε δ x : ℝ) (he : ε≠0) (hd : δ≠0) :
    0<ε^2*Real.cos x^2+δ^2*Real.sin x^2 := by
  have hh := Real.sin_sq_add_cos_sq x
  rcases eq_or_ne (Real.cos x) 0 with hc|hc
  · have hs : Real.sin x≠0 := by
      intro hs
      simp [hc,hs] at hh
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

private theorem radiusSq_denominator (ε δ n y : ℝ) (hn : n≠0) :
    circleRadiusSq ε δ n y = (ε^2*Real.cos (n*y)^2+δ^2*Real.sin (n*y)^2)/n^2 := by
  unfold circleRadiusSq
  simp only [rotatingP, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp

theorem actual_circle_radius_pos (ε δ n y : ℝ) (he : ε≠0) (hd : δ≠0) (hn : n≠0) :
    0 < circleRadius ε δ n y := by
  rw [circleRadius, Real.sqrt_pos, radiusSq_denominator ε δ n y hn]
  exact div_pos (rotating_denominator_pos ε δ _ he hd) (by positivity)

theorem actual_circle_radius_square (ε δ n y : ℝ) :
    circleRadius ε δ n y ^ 2 = circleRadiusSq ε δ n y :=
  Real.sq_sqrt (by unfold circleRadiusSq; positivity)

theorem actual_turning_rate_from_unit_row
    (ε δ n y : ℝ) (he : ε≠0) (hd : δ≠0) (hn : n≠0) :
    let p := rotatingP ε δ n y
    let p' := -rotatingQ ε δ n y
    (p 0 * p' 1 - p 1 * p' 0) / circleRadius ε δ n y ^ 2 =
      circleTurningRate ε δ n y := by
  dsimp only
  rw [actual_circle_radius_square, radiusSq_denominator ε δ n y hn]
  have E := actual_rotating_row_determinant ε δ n y
  rw [Matrix.det_fin_two] at E
  change rotatingP ε δ n y 0 * rotatingQ ε δ n y 1 -
    rotatingP ε δ n y 1 * rotatingQ ε δ n y 0 = _ at E
  simp only [Pi.neg_apply]
  rw [show rotatingP ε δ n y 0 * -rotatingQ ε δ n y 1 -
      rotatingP ε δ n y 1 * -rotatingQ ε δ n y 0 =
      -(rotatingP ε δ n y 0 * rotatingQ ε δ n y 1 -
        rotatingP ε δ n y 1 * rotatingQ ε δ n y 0) by ring]
  rw [E, circleTurningRate]
  field_simp [(rotating_denominator_pos ε δ _ he hd).ne']

private theorem actual_circle_p_second (ε δ n y : ℝ) (hn : n≠0) (k : Fin 2) :
    HasDerivAt (fun x => -rotatingQ ε δ n x k) (-(n^2)*rotatingP ε δ n y k) y := by
  have H : HasDerivAt (fun z : ℝ => n*z) n y := by
    simpa using (hasDerivAt_id y).const_mul n
  fin_cases k
  · exact (H.sin.const_mul ε).neg.congr_deriv (by
      change -(ε*(Real.cos (n*y)*n)) = -(n^2)*rotatingP ε δ n y 0
      simp only [rotatingP, Matrix.cons_val_zero]
      field_simp)
  · have X := (H.cos.const_mul δ).neg.neg
    change HasDerivAt (fun x => -(-δ*Real.cos (n*x))) _ y
    convert X using 1
    · funext x
      change -(-δ * Real.cos (n*x)) = - -(δ * Real.cos (n*x))
      ring
    · change -(n^2)*rotatingP ε δ n y 1 = -(-(δ * (-Real.sin (n*y)*n)))
      simp only [rotatingP, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp

section Jets
variable (ε δ n : ℝ) (he : ε≠0) (hd : δ≠0) (hn : n≠0)
include he hd hn

def circleRadiusMoment (ε δ n y : ℝ) : ℝ :=
  ∑ k, rotatingP ε δ n y k * (-rotatingQ ε δ n y k)

def circleRadiusMomentRate (ε δ n y : ℝ) : ℝ :=
  ∑ k, ((-rotatingQ ε δ n y k)^2 - n^2*(rotatingP ε δ n y k)^2)

theorem actual_circle_radius_rate (y : ℝ) :
    HasDerivAt (circleRadius ε δ n)
      (circleRadiusMoment ε δ n y / circleRadius ε δ n y) y := by
  have D := ((actual_rotating_q_negative_derivative ε δ n y hn 0).pow 2).add
    ((actual_rotating_q_negative_derivative ε δ n y hn 1).pow 2)
  have H : HasDerivAt (circleRadiusSq ε δ n) (2*circleRadiusMoment ε δ n y) y := by
    refine D.congr_deriv ?_
    simp only [circleRadiusMoment, Fin.sum_univ_two]
    ring
  have R := actual_circle_radius_pos ε δ n y he hd hn
  have P : 0 < circleRadiusSq ε δ n y := by
    rw [← actual_circle_radius_square]
    positivity
  have X := (Real.hasDerivAt_sqrt P.ne').comp y H
  refine X.congr_deriv ?_
  change 1/(2*circleRadius ε δ n y)*(2*circleRadiusMoment ε δ n y) = _
  field_simp

omit he hd in
private theorem moment_rate (y : ℝ) :
    HasDerivAt (circleRadiusMoment ε δ n) (circleRadiusMomentRate ε δ n y) y := by
  have H (k : Fin 2) := (actual_rotating_q_negative_derivative ε δ n y hn k).mul
    (actual_circle_p_second ε δ n y hn k)
  have X := (H 0).add (H 1)
  unfold circleRadiusMoment circleRadiusMomentRate
  simp only [Fin.sum_univ_two]
  refine X.congr_deriv ?_
  ring

private theorem radius_rate_rate (y : ℝ) :
    let r := circleRadius ε δ n y
    let m := circleRadiusMoment ε δ n y
    let m' := circleRadiusMomentRate ε δ n y
    HasDerivAt (fun x => circleRadiusMoment ε δ n x / circleRadius ε δ n x)
      ((m'*r - m*(m/r))/r^2) y :=
  (moment_rate ε δ n hn y).div (actual_circle_radius_rate ε δ n he hd hn y)
    (actual_circle_radius_pos ε δ n y he hd hn).ne'

theorem actual_circle_radius_second_contraction (y : ℝ) :
    let r := circleRadius ε δ n
    r y * deriv (deriv r) y = r y^2*(circleTurningRate ε δ n y)^2 - n^2*r y^2 := by
  dsimp only
  have E : deriv (circleRadius ε δ n) =
      fun x => circleRadiusMoment ε δ n x / circleRadius ε δ n x :=
    funext fun x => (actual_circle_radius_rate ε δ n he hd hn x).deriv
  rw [E, (radius_rate_rate ε δ n he hd hn y).deriv,
    ← actual_turning_rate_from_unit_row ε δ n y he hd hn]
  have R := (actual_circle_radius_pos ε δ n y he hd hn).ne'
  have S := actual_circle_radius_square ε δ n y
  unfold circleRadiusSq at S
  simp only [circleRadiusMoment, circleRadiusMomentRate, Fin.sum_univ_two, Pi.neg_apply]
  field_simp
  linear_combination
    ((rotatingQ ε δ n y 0)^2 + (rotatingQ ε δ n y 1)^2 +
      n^2*(circleRadius ε δ n y ^ 2)) * S

def circleAdjoint (ε δ n : ℝ) (f : ℝ → ℝ) (k : Fin 2) : ℝ → ℝ :=
  -(deriv (fun x => rotatingP ε δ n x k * f x))

def circleMarkMap (ε δ n : ℝ) (f : Fin 2 → ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ k, rotatingP ε δ n y k * deriv (f k) y

omit he hd hn in
private theorem second_deriv_mul_at (p p' p'' f : ℝ → ℝ) (y : ℝ)
    (P : ∀ x, HasDerivAt p (p' x) x) (P' : HasDerivAt p' (p'' y) y)
    (F : ContDiff ℝ 2 f) :
    deriv (deriv (fun x => p x * f x)) y =
      p'' y*f y+2*p' y*deriv f y+p y*deriv (deriv f) y := by
  have L (x : ℝ) := (P x).mul (F.differentiable (by norm_num) x).hasDerivAt
  have H : deriv (fun x => p x*f x) = fun x => p' x*f x+p x*deriv f x :=
    funext fun x => (L x).deriv
  have F' : ContDiff ℝ 1 (deriv f) := F.deriv' (n:=1)
  have A := (P'.mul (F.differentiable (by norm_num) y).hasDerivAt).add
    ((P y).mul (F'.differentiable (by norm_num) y).hasDerivAt)
  rw [H]
  have A' := A.deriv
  change deriv (fun x => p' x*f x+p x*deriv f x) y = _ at A'
  rw [A']
  ring

theorem original_circle_DDadj_factorization (f : ℝ → ℝ) (F : ContDiff ℝ 2 f) (y : ℝ) :
    let r := circleRadius ε δ n
    circleMarkMap ε δ n (circleAdjoint ε δ n f) y =
      r y*(-deriv (deriv (fun x => r x*f x)) y + (circleTurningRate ε δ n y)^2*r y*f y) := by
  dsimp only
  have rr := actual_circle_radius_rate ε δ n he hd hn
  have hp (k : Fin 2) := second_deriv_mul_at (fun x => rotatingP ε δ n x k)
    (fun x => -rotatingQ ε δ n x k) (fun x => -(n^2)*rotatingP ε δ n x k)
    f y (fun x => actual_rotating_q_negative_derivative ε δ n x hn k)
    (actual_circle_p_second ε δ n y hn k) F
  have hr : deriv (deriv (fun x => circleRadius ε δ n x*f x)) y =
      deriv (deriv (circleRadius ε δ n)) y * f y +
      2 * (circleRadiusMoment ε δ n y / circleRadius ε δ n y) * deriv f y +
        circleRadius ε δ n y * deriv (deriv f) y := by
    exact second_deriv_mul_at (circleRadius ε δ n)
      (fun x => circleRadiusMoment ε δ n x/circleRadius ε δ n x)
      (deriv (deriv (circleRadius ε δ n))) f y rr
      (by
        have E : deriv (circleRadius ε δ n) =
            fun x => circleRadiusMoment ε δ n x / circleRadius ε δ n x :=
          funext fun x => (rr x).deriv
        rw [E]
        let J := radius_rate_rate ε δ n he hd hn y
        exact J.congr_deriv J.deriv.symm) F
  rw [hr]
  unfold circleMarkMap circleAdjoint
  simp_rw [deriv.neg, hp]
  simp only [Fin.sum_univ_two]
  have M := actual_circle_radius_second_contraction ε δ n he hd hn y
  have S := actual_circle_radius_square ε δ n y
  unfold circleRadiusSq at S
  unfold circleRadiusMoment
  simp only [Fin.sum_univ_two]
  have R := (actual_circle_radius_pos ε δ n y he hd hn).ne'
  field_simp
  linear_combination
    f y * M + (deriv (deriv f) y - n^2 * f y) * S
end Jets

theorem original_circle_turn_potential_uniform_positive
    (ε δ n : ℝ) (he : ε≠0) (hd : δ≠0) (hn : n≠0) (y : ℝ) :
    0 < (|n*ε*δ|/(ε^2+δ^2))^2 ∧
      (|n*ε*δ|/(ε^2+δ^2))^2 ≤ (circleTurningRate ε δ n y)^2 := by
  have P : 0<ε^2+δ^2 := by positivity
  have Z : 0 < |n*ε*δ| := abs_pos.mpr (mul_ne_zero (mul_ne_zero hn he) hd)
  have B := div_pos Z P
  refine ⟨sq_pos_of_pos B,?_⟩
  have E := rotating_denominator_pos ε δ (n*y) he hd
  have L : ε^2*Real.cos (n*y)^2+δ^2*Real.sin (n*y)^2 ≤ ε^2+δ^2 := by
    have hc : Real.cos (n*y)^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq (n*y), sq_nonneg (Real.sin (n*y))]
    have hs : Real.sin (n*y)^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq (n*y), sq_nonneg (Real.cos (n*y))]
    simpa using add_le_add (mul_le_mul_of_nonneg_left hc (sq_nonneg ε))
      (mul_le_mul_of_nonneg_left hs (sq_nonneg δ))
  have C : |n*ε*δ|/(ε^2+δ^2) ≤ |circleTurningRate ε δ n y| := by
    unfold circleTurningRate
    rw [abs_div, abs_of_pos E]
    exact div_le_div_of_nonneg_left Z.le E L
  simpa only [sq_abs] using pow_le_pow_left₀ B.le C 2

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.actual_circle_radius_pos
#print axioms SAQG.Sections.Gravity.Section11.actual_turning_rate_from_unit_row
#print axioms SAQG.Sections.Gravity.Section11.actual_circle_radius_second_contraction
#print axioms SAQG.Sections.Gravity.Section11.original_circle_DDadj_factorization
#print axioms SAQG.Sections.Gravity.Section11.original_circle_turn_potential_uniform_positive
