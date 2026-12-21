import Gravity.Section11CircleDifferential
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Original periodic circle: actual DD† has strict Friedrichs energy
on the periodic classical core. Show positivity by boundary cancellation,
not by simply naming the differential expression positive. -/
open MeasureTheory Matrix Set
open scoped Matrix
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
noncomputable section

private theorem radius_periodic (ε δ : ℝ) (n : ℕ) :
    Function.Periodic (circleRadius ε δ (n:ℝ)) (2*Real.pi) := by
  intro x
  unfold circleRadius circleRadiusSq
  simp only [rotatingP,cons_val_zero,cons_val_one]
  rw [mul_add,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]

private theorem radius_C2 (ε δ n : ℝ) (he : ε≠0) (hd : δ≠0) (hn : n≠0) :
    ContDiff ℝ 2 (circleRadius ε δ n) := by
  have C : ContDiff ℝ 2 (circleRadiusSq ε δ n) := by
    unfold circleRadiusSq rotatingP
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero]
    fun_prop
  have hp (x : ℝ) : circleRadiusSq ε δ n x ≠ 0 := by
    rw [← actual_circle_radius_square]
    exact pow_ne_zero _ (actual_circle_radius_pos ε δ n x he hd hn).ne'
  exact C.sqrt hp

private theorem turning_continuous (ε δ n : ℝ) (he : ε≠0) (hd : δ≠0) (hn : n≠0) :
    Continuous (circleTurningRate ε δ n) := by
  have G (x : ℝ) : circleTurningRate ε δ n x =
      (rotatingP ε δ n x 0 * -rotatingQ ε δ n x 1 -
        rotatingP ε δ n x 1 * -rotatingQ ε δ n x 0)/(circleRadius ε δ n x)^2 :=
    (actual_turning_rate_from_unit_row ε δ n x he hd hn).symm
  have H : circleTurningRate ε δ n = fun x =>
      (rotatingP ε δ n x 0 * -rotatingQ ε δ n x 1 -
        rotatingP ε δ n x 1 * -rotatingQ ε δ n x 0)/(circleRadius ε δ n x)^2 := funext G
  rw [H]
  have C : Continuous (fun x : ℝ => rotatingP ε δ n x 0 * -rotatingQ ε δ n x 1 -
      rotatingP ε δ n x 1 * -rotatingQ ε δ n x 0) := by
    simp only [rotatingP,rotatingQ,Matrix.cons_val_one,Matrix.cons_val_zero]
    fun_prop
  exact C.div ((radius_C2 ε δ n he hd hn).continuous.pow 2)
    (fun x => pow_ne_zero _ (actual_circle_radius_pos ε δ n x he hd hn).ne')

private theorem periodic_derivative {f : ℝ → ℝ} {L : ℝ} (H : Function.Periodic f L)
    (D : Differentiable ℝ f) :
    Function.Periodic (deriv f) L := by
  intro x
  have E : (fun t => f (t+L)) = f := funext H
  have K : HasDerivAt (fun t : ℝ => t+L) 1 x := by
    simpa using (hasDerivAt_id x).add_const L
  have J := (D (x+L)).hasDerivAt.comp x K
  have W := J.deriv
  change deriv (fun t => f (t+L)) x = _ at W
  rw [E,mul_one] at W
  exact W.symm

theorem original_periodic_circle_energy_exact
    (ε δ : ℝ) (n : ℕ) (he : ε≠0) (hd : δ≠0) (hn : n≠0)
    (f : ℝ → ℝ) (F : ContDiff ℝ 2 f) (P : Function.Periodic f (2*Real.pi)) :
    let L := 2*Real.pi
    let r := circleRadius ε δ (n:ℝ)
    let u := fun x => r x*f x
    (∫ x in (0:ℝ)..L,
      f x*circleMarkMap ε δ n (circleAdjoint ε δ n f) x) =
        ∫ x in (0:ℝ)..L, (deriv u x)^2+(circleTurningRate ε δ n x)^2*(u x)^2 := by
  dsimp only
  let L := 2*Real.pi
  let r := circleRadius ε δ (n:ℝ)
  let u := fun x => r x*f x
  let V := fun x => (circleTurningRate ε δ n x)^2
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  have Cu : ContDiff ℝ 2 u := (radius_C2 ε δ _ he hd hnR).mul F
  have Cu' : ContDiff ℝ 1 (deriv u) := Cu.deriv' (n:=1)
  have Per : Function.Periodic u L := fun x => by
    dsimp only [u,r,L]
    rw [radius_periodic ε δ n x, P x]
  have Per' := periodic_derivative Per (Cu.differentiable (by norm_num))
  have E : u L=u 0 := by simpa only [zero_add] using Per 0
  have E' : deriv u L=deriv u 0 := by simpa only [zero_add] using Per' 0
  have I := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=L) Cu.continuous.continuousOn Cu'.continuous.continuousOn
    (fun x _ => (Cu.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (Cu'.differentiable (by norm_num) x).hasDerivAt)
    (Cu'.continuous.intervalIntegrable 0 L)
    ((Cu'.continuous_deriv (by norm_num)).intervalIntegrable 0 L)
  rw [E,E',sub_self,zero_sub] at I
  have FV : Continuous V := (turning_continuous ε δ _ he hd hnR).pow 2
  have I₀ : IntervalIntegrable (fun x => u x * deriv (deriv u) x) volume 0 L :=
    (Cu.continuous.mul (Cu'.continuous_deriv (by norm_num))).intervalIntegrable 0 L
  have I₁ : IntervalIntegrable (fun x => V x*(u x)^2) volume 0 L :=
    (FV.mul (Cu.continuous.pow 2)).intervalIntegrable 0 L
  have I₂ : IntervalIntegrable (fun x => (deriv u x)^2) volume 0 L :=
    (Cu'.continuous.pow 2).intervalIntegrable 0 L
  change (∫ x in (0:ℝ)..L, f x*circleMarkMap ε δ n (circleAdjoint ε δ n f) x) =
    ∫ x in (0:ℝ)..L,(deriv u x)^2+V x*(u x)^2
  calc
    _ = ∫ x in (0:ℝ)..L, -(u x*deriv (deriv u) x)+ V x*(u x)^2 := by
      apply intervalIntegral.integral_congr
      intro x _
      change f x*circleMarkMap ε δ n (circleAdjoint ε δ n f) x =
        -(u x*deriv (deriv u) x)+V x*(u x)^2
      rw [original_circle_DDadj_factorization ε δ _ he hd hnR f F]
      change f x*(r x*(-deriv (deriv u) x+V x*r x*f x))=_
      simp only [u]
      ring
    _ = _ := by
      have J := intervalIntegral.integral_add I₀.neg I₁
      change (∫ x in (0:ℝ)..L, -(u x*deriv (deriv u) x)+V x*(u x)^2) =
        (∫ x in (0:ℝ)..L, -(u x*deriv (deriv u) x))+
          (∫ x in (0:ℝ)..L,V x*(u x)^2) at J
      rw [J, intervalIntegral.integral_add I₂ I₁, intervalIntegral.integral_neg, I, neg_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      exact (pow_two (deriv u x)).symm

theorem original_periodic_circle_DDadj_kernel_trivial_in_period
    (ε δ : ℝ) (n : ℕ) (he : ε≠0) (hd : δ≠0) (hn : n≠0)
    (f : ℝ → ℝ) (F : ContDiff ℝ 2 f) (P : Function.Periodic f (2*Real.pi))
    (D : ∀ x, circleMarkMap ε δ n (circleAdjoint ε δ n f) x=0) :
    EqOn f 0 (Icc 0 (2*Real.pi)) := by
  let L := 2*Real.pi
  let r := circleRadius ε δ (n:ℝ)
  let u := fun x => r x*f x
  let V := fun x => (circleTurningRate ε δ n x)^2
  let q := fun x => (deriv u x)^2+V x*(u x)^2
  have hp : 0<L := by unfold L; positivity
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  have E := original_periodic_circle_energy_exact ε δ n he hd hn f F P
  dsimp only at E
  simp_rw [D,mul_zero] at E
  have Q : (∫ x in (0:ℝ)..L, q x)=0 := by simpa only [intervalIntegral.integral_zero] using E.symm
  have c : ContDiff ℝ 2 u := (radius_C2 ε δ _ he hd hnR).mul F
  have H : Continuous q := (c.deriv' (n:=1)).continuous.pow 2 |>.add
    (((turning_continuous ε δ _ he hd hnR).pow 2).mul (c.continuous.pow 2))
  have q0 : 0 ≤ q := fun x => by unfold q V; positivity
  have J : q =ᵐ[volume.restrict (Ioc 0 L)] 0 := (integral_eq_zero_iff_of_nonneg q0
    (H.intervalIntegrable 0 L).1).1 (by rwa [intervalIntegral.integral_of_le hp.le] at Q)
  rw [restrict_Ioc_eq_restrict_Icc] at J
  have K := Measure.eqOn_Icc_of_ae_eq volume hp.ne J H.continuousOn continuous_const.continuousOn
  intro x hx
  have z := K hx
  change (deriv u x)^2+V x*(u x)^2=0 at z
  have vpos : 0<V x := (original_circle_turn_potential_uniform_positive ε δ _ he hd hnR x).1.trans_le
    (original_circle_turn_potential_uniform_positive ε δ _ he hd hnR x).2
  have j : u x=0 := by
    by_contra N
    have m : 0<V x*(u x)^2 := mul_pos vpos (sq_pos_of_ne_zero N)
    linarith [sq_nonneg (deriv u x)]
  exact (mul_eq_zero.mp j).resolve_left (actual_circle_radius_pos ε δ _ x he hd hnR).ne'

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.original_periodic_circle_energy_exact
#print axioms SAQG.Sections.Gravity.Section11.original_periodic_circle_DDadj_kernel_trivial_in_period
