import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §26, lines 7465–7470: an explicit pair of distinct local resolved
internal motions under the same internal 3-form and the same horizontal
history. This is a genuine local chart calculation (flat positive chart
of a compact target); this file does not construct the global torus or
extend the 2-form outside the local chart. -/
open scoped Matrix
noncomputable section
namespace SAQG.Gravity.AreaCarrier
set_option maxHeartbeats 1200000

abbrev InternalHistoryVec := Fin 3→ℝ

def localInternalPotential (y w z : InternalHistoryVec) : ℝ :=
  -2*y 2*(w 0*z 1-w 1*z 0)

def localInternalThreeForm (a b c : InternalHistoryVec) : ℝ :=
  -2*(a 0*b 1*c 2+a 1*b 2*c 0+a 2*b 0*c 1-
    (a 0*b 2*c 1+a 1*b 0*c 2+a 2*b 1*c 0))

/-- Exterior derivative of the actual same local two-form on constant
coordinate directions. -/
theorem local_internal_three_form_is_actual_exterior_derivative (y a b c : InternalHistoryVec) :
    deriv (fun t : ℝ => localInternalPotential (y+t • a) b c) 0-
      deriv (fun t : ℝ => localInternalPotential (y+t • b) a c) 0+
      deriv (fun t : ℝ => localInternalPotential (y+t • c) a b) 0=localInternalThreeForm a b c := by
  have hd (u v w : InternalHistoryVec) :
      deriv (fun t : ℝ => localInternalPotential (y+t • u) v w) 0=
      -2*u 2*(v 0*w 1-v 1*w 0) := by
    have hx : HasDerivAt (fun t : ℝ => y 2+t*u 2) (u 2) 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (u 2)).const_add (y 2)
    exact ((hx.const_mul (-2)).mul_const _).deriv
  rw [hd,hd,hd]
  unfold localInternalThreeForm
  ring

def helicalInternalSheet (eps t ell : ℝ) : InternalHistoryVec :=
  ![eps/Real.sqrt 2 * Real.sin t,-eps/Real.sqrt 2 * Real.cos t,ell/2]

def helicalInternalC (eps t : ℝ) : InternalHistoryVec :=
  ![eps/Real.sqrt 2 * Real.cos t,eps/Real.sqrt 2 * Real.sin t,0]

def helicalInternalD : InternalHistoryVec := ![0,0,1/2]

def helicalInternalForce (C : InternalHistoryVec) : InternalHistoryVec := ![-C 1,C 0,0]

def localInternalDot (a b : InternalHistoryVec) : ℝ := ∑ i,a i*b i

theorem helical_internal_true_sheet_velocities (eps t ell : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => helicalInternalSheet eps s ell i) (helicalInternalC eps t i) t ∧
    HasDerivAt (fun s => helicalInternalSheet eps t s i) (helicalInternalD i) ell := by
  fin_cases i
  · exact ⟨(Real.hasDerivAt_sin t).const_mul _,hasDerivAt_const _ _⟩
  · refine ⟨?_,hasDerivAt_const _ _⟩
    simpa [helicalInternalSheet,helicalInternalC,neg_div,neg_mul,mul_neg] using ((Real.hasDerivAt_cos t).neg).const_mul (eps/Real.sqrt 2)
  · refine ⟨hasDerivAt_const _ _,?_⟩
    simpa [helicalInternalSheet,helicalInternalD] using (hasDerivAt_id' ell).div_const 2

theorem helical_internal_force_is_raised_same_three_form (C w : InternalHistoryVec) :
    localInternalDot w (helicalInternalForce C)=localInternalThreeForm w C helicalInternalD := by
  norm_num [localInternalDot,Fin.sum_univ_three,localInternalThreeForm,helicalInternalForce,helicalInternalD]
  ring

theorem helical_internal_force_is_actual_acceleration (eps t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => helicalInternalC eps s i) (helicalInternalForce (helicalInternalC eps t) i) t := by
  fin_cases i
  · simpa [helicalInternalC,helicalInternalForce] using
      (Real.hasDerivAt_cos t).const_mul (eps/Real.sqrt 2)
  · exact (Real.hasDerivAt_sin t).const_mul _
  · exact hasDerivAt_const _ _

theorem helical_internal_lift_has_original_normalization (eps t : ℝ) (he : eps^2=1) :
    localInternalDot (helicalInternalC eps t) (helicalInternalC eps t)=1/2 ∧
      localInternalDot (helicalInternalC eps t) helicalInternalD=0 ∧
      localInternalDot helicalInternalD helicalInternalD=1/4 := by
  have hs : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hsmall : (eps/Real.sqrt 2)^2=1/2 := by rw [div_pow,hs,he]
  refine ⟨?_,by norm_num [localInternalDot,Fin.sum_univ_three,helicalInternalC,helicalInternalD],
    by norm_num [localInternalDot,Fin.sum_univ_three,helicalInternalD]⟩
  norm_num [localInternalDot,Fin.sum_univ_three,helicalInternalC]
  have e := Real.sin_sq_add_cos_sq t
  nlinarith only [congrArg (fun v : ℝ => v*(Real.sin t)^2) hsmall,
    congrArg (fun v : ℝ => v*(Real.cos t)^2) hsmall,e]

/-- With horizontal `X=(t,ell/2,a₁,a₂)`, the two phases obey the same
normalization and horizontal force, but their real internal torque
components differ at the same event. -/
theorem actual_local_internal_torques_are_distinct_same_horizontal_gauge :
    (-1+localInternalDot (helicalInternalC 1 0) (helicalInternalC 1 0):ℝ)= -(1/2) ∧
    (-1+localInternalDot (helicalInternalC (-1) 0) (helicalInternalC (-1) 0):ℝ)= -(1/2) ∧
    ((1/4:ℝ)+localInternalDot helicalInternalD helicalInternalD)=1/2 ∧
    helicalInternalForce (helicalInternalC 1 0) 1 ≠ helicalInternalForce (helicalInternalC (-1) 0) 1 := by
  obtain ⟨h1,_,hD⟩ := helical_internal_lift_has_original_normalization 1 0 (by norm_num)
  obtain ⟨hm,_,_⟩ := helical_internal_lift_has_original_normalization (-1) 0 (by norm_num)
  rw [h1,hm,hD]
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  have hp : 0<Real.sqrt (2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  norm_num [helicalInternalForce,helicalInternalC]
  have hpp := one_div_pos.mpr hp
  intro hEq
  simp only [div_eq_mul_inv,neg_mul,one_mul] at hEq hpp
  linarith only [hEq,hpp]

#print axioms local_internal_three_form_is_actual_exterior_derivative
#print axioms helical_internal_true_sheet_velocities
#print axioms helical_internal_force_is_raised_same_three_form
#print axioms helical_internal_force_is_actual_acceleration
#print axioms helical_internal_lift_has_original_normalization
#print axioms actual_local_internal_torques_are_distinct_same_horizontal_gauge
end SAQG.Gravity.AreaCarrier
