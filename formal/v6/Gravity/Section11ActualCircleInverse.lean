import Gravity.Section11PeriodicInverse
import Gravity.Section11CircleEnergy
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The original regular rotating marks, not an arbitrary proxy:
the exact differential DD† factorization has a classical periodic inverse
on continuous periodic readings. Finite coarea is a different, already
independently verified measure law. -/
open MeasureTheory Matrix Set
open scoped Matrix
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

def actualCircleLength : ℝ := 2*Real.pi

theorem actual_circle_length_positive : 0<actualCircleLength := by
  unfold actualCircleLength
  positivity

private theorem circleRadius_periodic_exact (ε δ : ℝ) (n : ℕ) :
    Function.Periodic (circleRadius ε δ (n:ℝ)) actualCircleLength := by
  intro x
  unfold circleRadius circleRadiusSq actualCircleLength
  simp only [rotatingP,cons_val_zero,cons_val_one]
  rw [mul_add,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]

private theorem circleRadius_contDiff (ε δ n : ℝ) (he : ε≠0) (hd : δ≠0) (hn : n≠0) :
    ContDiff ℝ 2 (circleRadius ε δ n) := by
  have C : ContDiff ℝ 2 (circleRadiusSq ε δ n) := by
    unfold circleRadiusSq rotatingP
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero]
    fun_prop
  exact C.sqrt (fun x => by
    rw [← actual_circle_radius_square]
    exact pow_ne_zero _ (actual_circle_radius_pos ε δ n x he hd hn).ne')

private theorem circleTurn_periodic_exact (ε δ : ℝ) (n : ℕ) :
    Function.Periodic (circleTurningRate ε δ (n:ℝ)) actualCircleLength := by
  intro x
  unfold circleTurningRate actualCircleLength
  rw [mul_add,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]

private theorem circleTurn_continuous_exact (ε δ n : ℝ) (he : ε≠0) (hd : δ≠0) (hn : n≠0) :
    Continuous (circleTurningRate ε δ n) := by
  have H : circleTurningRate ε δ n = fun x =>
      (rotatingP ε δ n x 0 * -rotatingQ ε δ n x 1 -
        rotatingP ε δ n x 1 * -rotatingQ ε δ n x 0)/(circleRadius ε δ n x)^2 :=
    funext fun x => (actual_turning_rate_from_unit_row ε δ n x he hd hn).symm
  rw [H]
  have C : Continuous (fun x : ℝ => rotatingP ε δ n x 0 * -rotatingQ ε δ n x 1 -
      rotatingP ε δ n x 1 * -rotatingQ ε δ n x 0) := by
    simp only [rotatingP,rotatingQ,Matrix.cons_val_one,Matrix.cons_val_zero]
    fun_prop
  exact C.div ((circleRadius_contDiff ε δ n he hd hn).continuous.pow 2)
    (fun x => pow_ne_zero _ (actual_circle_radius_pos ε δ n x he hd hn).ne')

private theorem boundedPeriodicReal_exists_bound (f : ℝ → ℝ) (CF : Continuous f)
    (PF : Function.Periodic f actualCircleLength) : ∃ B : ℝ, ∀ x, ‖f x‖≤B := by
  have N : (Icc (0:ℝ) actualCircleLength).Nonempty :=
    ⟨0,by simp [actual_circle_length_positive.le]⟩
  obtain ⟨u, uh, U⟩ := isCompact_Icc.exists_isMaxOn N CF.norm.continuousOn
  refine ⟨‖f u‖,fun x => ?_⟩
  let k := toIcoDiv actual_circle_length_positive 0 x
  have X : x-k • actualCircleLength ∈ Icc (0:ℝ) actualCircleLength :=
    Ico_subset_Icc_self (by
      simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico actual_circle_length_positive 0 x)
  have H : f (x-k • actualCircleLength) = f x := PF.sub_zsmul_eq k
  rw [← H]
  exact U X

def boundedPeriodicReal (f : ℝ → ℝ) (CF : Continuous f)
    (PF : Function.Periodic f actualCircleLength) : BoundedRealLine :=
  BoundedContinuousFunction.ofNormedAddCommGroup f CF
    (Classical.choose (boundedPeriodicReal_exists_bound f CF PF))
    (Classical.choose_spec (boundedPeriodicReal_exists_bound f CF PF))

private theorem boundedPeriodicReal_apply (f : ℝ → ℝ) (CF : Continuous f)
    (PF : Function.Periodic f actualCircleLength) (x : ℝ) :
    boundedPeriodicReal f CF PF x=f x := rfl

theorem original_registered_periodic_circle_DDadj_has_inverse
    (ε δ : ℝ) (n : ℕ) (he : ε≠0) (hd : δ≠0) (hn : n≠0)
    (q : ℝ → ℝ) (C : Continuous q) (P : Function.Periodic q actualCircleLength) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ Function.Periodic f actualCircleLength ∧
      ∀ x, circleMarkMap ε δ n (circleAdjoint ε δ n f) x=q x := by
  have N : (n:ℝ)≠0 := by exact_mod_cast hn
  let r := circleRadius ε δ (n:ℝ)
  let b := circleTurningRate ε δ (n:ℝ)
  let ℓ := (|(n:ℝ)*ε*δ|/(ε^2+δ^2))^2
  have Lo (x : ℝ) : 0<ℓ ∧ ℓ≤(b x)^2 :=
    original_circle_turn_potential_uniform_positive ε δ n he hd N x
  have Rp (x : ℝ) : 0<r x := actual_circle_radius_pos ε δ n x he hd N
  have CR : ContDiff ℝ 2 r := circleRadius_contDiff ε δ _ he hd N
  have VP : Function.Periodic (fun x => (b x)^2) actualCircleLength :=
    fun x => congrArg (·^2) (circleTurn_periodic_exact ε δ n x)
  let V := boundedPeriodicReal (fun x => (b x)^2)
    ((circleTurn_continuous_exact ε δ _ he hd N).pow 2) VP
  have FCP : Function.Periodic (fun x => q x/r x) actualCircleLength := by
    intro x
    change q (x+actualCircleLength)/circleRadius ε δ n (x+actualCircleLength) =
      q x/circleRadius ε δ n x
    rw [P x,circleRadius_periodic_exact ε δ n x]
  let g := boundedPeriodicReal (fun x => q x/r x) (C.div CR.continuous (fun x => (Rp x).ne')) FCP
  have place (x : ℝ) : ℓ≤V x ∧ V x≤‖V‖+ℓ+1 := by
    refine ⟨(Lo x).2,?_⟩
    have Cx := (le_abs_self (V x)).trans (V.norm_coe_le_norm x)
    linarith [(Lo x).1]
  obtain ⟨u,uP,uC,U⟩ := original_variable_positive_circle_poisson actualCircleLength
    ℓ (‖V‖+ℓ+1) (Lo 0).1 V g place VP FCP
  let f := fun x => u x/r x
  have CF : ContDiff ℝ 2 f := uC.div CR (fun x => (Rp x).ne')
  have PF : Function.Periodic f actualCircleLength := by
    intro x
    exact congrArg₂ (·/·) (uP x) (circleRadius_periodic_exact ε δ n x)
  refine ⟨f,CF,PF,fun x => ?_⟩
  have R : (fun x => r x*f x)=(u:ℝ→ℝ) := by
    funext x
    unfold f
    field_simp [(Rp x).ne']
  have H := original_circle_DDadj_factorization ε δ n he hd N f CF x
  change circleMarkMap ε δ n (circleAdjoint ε δ n f) x =
    r x*(-deriv (deriv (fun x => r x*f x)) x + (b x)^2*r x*f x) at H
  rw [H,R]
  have E : (b x)^2*r x*f x=V x*u x := by
    change (b x)^2*r x*(u x/r x)=(b x)^2*u x
    field_simp [(Rp x).ne']
  rw [E,U]
  change r x*(q x/r x) = q x
  field_simp [(Rp x).ne']

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.original_registered_periodic_circle_DDadj_has_inverse
