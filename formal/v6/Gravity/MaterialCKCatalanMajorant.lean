import Gravity.MaterialCKScalarMajorant
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Actual convergent expansion of the positive scalar CK majorant.
Catalan coefficients are bounded by 4^n, the Cauchy product proves
the generating-function identity, and a quantitative small disk picks
the correct square-root branch without presuming the binomial series. -/
open Filter Set
open scoped BigOperators
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

def catalanTerms (q : ℝ) (n : ℕ) : ℝ := (catalan n:ℝ)*q^n

def catalanAnalyticSum (q : ℝ) : ℝ := ∑' n : ℕ, catalanTerms q n

private theorem catalan_le_four_pow (n : ℕ) : catalan n≤4^n := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow _)

theorem catalanTerm_norm_bound (q : ℝ) (n : ℕ) :
    ‖catalanTerms q n‖ ≤ (4*|q|)^n := by
  rw [catalanTerms,norm_mul,Real.norm_of_nonneg (by positivity : 0≤(catalan n:ℝ)),norm_pow,
    Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast catalan_le_four_pow n) (by positivity)

theorem summed_catalan_absolute (q : ℝ) (hq : 4*|q|<1) :
    Summable (fun n => ‖catalanTerms q n‖) := by
  refine (summable_geometric_of_lt_one (by positivity) hq).of_norm_bounded (fun n => ?_)
  simpa only [norm_norm] using catalanTerm_norm_bound q n

theorem actual_summed_catalan_quadratic (q : ℝ) (hq : 4*|q|<1) :
    catalanAnalyticSum q = 1+q*(catalanAnalyticSum q)^2 := by
  have S := summed_catalan_absolute q hq
  have E (n : ℕ) : (∑ p ∈ Finset.antidiagonal n, catalanTerms q p.1*catalanTerms q p.2) =
      (catalan (n+1):ℝ)*q^n := by
    rw [catalan_succ',Nat.cast_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have h := Finset.mem_antidiagonal.1 hp
    simp only [catalanTerms,Nat.cast_mul]
    rw [show (catalan p.1 : ℝ)*q^p.1*((catalan p.2:ℝ)*q^p.2) =
        ((catalan p.1:ℝ)*(catalan p.2:ℝ))*(q^p.1*q^p.2) by ring, ← pow_add,h]
  have K := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm S S
  have eq : (catalanAnalyticSum q)^2 = ∑' n, (catalan (n+1):ℝ)*q^n := by
    rw [sq]
    exact K.trans (tsum_congr E)
  rw [eq,← tsum_mul_left]
  unfold catalanAnalyticSum
  rw [S.of_norm.tsum_eq_zero_add]
  simp only [catalanTerms,catalan_zero,Nat.cast_one,pow_zero,mul_one,add_right_inj]
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

theorem summed_catalan_norm_bound (q : ℝ) (hq : 4*|q|<1) :
    |catalanAnalyticSum q| ≤ (1-4*|q|)⁻¹ := by
  have B := summed_catalan_absolute q hq
  have H := norm_tsum_le_tsum_norm B
  rw [Real.norm_eq_abs] at H
  refine H.trans ?_
  rw [← tsum_geometric_of_lt_one (by positivity : 0≤4*|q|) hq]
  exact B.tsum_le_tsum (catalanTerm_norm_bound q) (summable_geometric_of_lt_one (by positivity) hq)

theorem actual_summed_catalan_sqrt_branch (q : ℝ) (hq : |q| < 1/8) :
    Real.sqrt (1-4*q) = 1-2*q*catalanAnalyticSum q := by
  have h : 4*|q|<1 := by linarith
  have C := summed_catalan_norm_bound q h
  have C' : |catalanAnalyticSum q|<2 := by
    apply C.trans_lt
    rw [← one_div,(div_lt_iff₀ (by linarith : 0<1-4*|q|))]
    linarith
  have M : |2*q*catalanAnalyticSum q|<1 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    nlinarith [mul_le_mul_of_nonneg_left C'.le (abs_nonneg q)]
  have NN : 0≤1-2*q*catalanAnalyticSum q := by
    linarith [le_abs_self (2*q*catalanAnalyticSum q)]
  have Q := actual_summed_catalan_quadratic q h
  have E : (1-2*q*catalanAnalyticSum q)^2=1-4*q := by
    linear_combination -4*q*Q
  rw [← E,Real.sqrt_sq NN]

def majorantTimeCoefficient (R C k z : ℝ) (n : ℕ) : ℝ :=
  (catalan n:ℝ)*k^n*(C*R)^(n+1)/(R-z)^(2*n+1)

theorem majorant_time_coefficient_nonnegative (R C k z : ℝ)
    (hR : 0≤R) (hC : 0≤C) (hk : 0≤k) (hz : z<R) (n : ℕ) :
    0≤majorantTimeCoefficient R C k z n := by
  unfold majorantTimeCoefficient
  have hp : 0<R-z := sub_pos.mpr hz
  positivity

theorem actual_scalar_majorant_has_positive_convergent_time_expansion
    (R C k t z : ℝ) (hk : 0<k) (hz : z<R)
    (hm : |k*C*R*t/(R-z)^2| < 1/8) :
    (Summable (fun n => ‖majorantTimeCoefficient R C k z n * t^(n+1)‖)) ∧
    (∑' n, majorantTimeCoefficient R C k z n * t^(n+1)) =
      scalarMajorant R C k (t,z) := by
  let a := R-z
  let q := k*C*R*t/a^2
  have a0 : 0<a := sub_pos.mpr hz
  have h : 4*|q|<1 := by change |q|<1/8 at hm; linarith
  have E (n : ℕ) :
      majorantTimeCoefficient R C k z n * t^(n+1)=a/k*q*catalanTerms q n := by
    change (catalan n:ℝ)*k^n*(C*R)^(n+1)/a^(2*n+1)*t^(n+1) =
      a/k*(k*C*R*t/a^2)*((catalan n:ℝ)*(k*C*R*t/a^2)^n)
    rw [pow_add a (2*n) 1,pow_one,pow_mul,pow_succ (C*R) n,pow_succ t n]
    simp only [div_pow,mul_pow]
    field_simp [hk.ne',a0.ne']
  simp_rw [E]
  refine ⟨?_,?_⟩
  · simp_rw [norm_mul]
    simpa only [← norm_mul] using (summed_catalan_absolute q h).mul_left ‖a/k*q‖
  · rw [tsum_mul_left]
    change a/k*q*catalanAnalyticSum q = _
    have L : discriminant R C k (t,z)=a^2*(1-4*q) := by
      unfold discriminant q a
      dsimp only
      field_simp [a0.ne']
    rw [scalarMajorant,L,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq a0.le,
      actual_summed_catalan_sqrt_branch q hm]
    change a/k*q*catalanAnalyticSum q = (a-a*(1-2*q*catalanAnalyticSum q))/(2*k)
    field_simp [hk.ne']
    ring

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.catalanTerm_norm_bound
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_summed_catalan_quadratic
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_summed_catalan_sqrt_branch
#print axioms SAQG.Sections.Gravity.MaterialCK.majorant_time_coefficient_nonnegative
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_scalar_majorant_has_positive_convergent_time_expansion
