import Gravity.MaterialCKCoefficientComparison
import Mathlib.RingTheory.MvPowerSeries.Order

/-! The true normal-variable integration and weighted-order comparison
for a formal CK recurrence. Weight 1 in the normal variable, 0 in
every tangential variable. These lemmas explain why the formal Picard
iteration advances one normal degree despite tangential differentiation. -/
open scoped BigOperators
open MvPowerSeries
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
noncomputable section

def timePrimitive {σ : Type*} [DecidableEq σ] (t : σ)
    (f : MvPowerSeries σ ℝ) : MvPowerSeries σ ℝ :=
  fun d => if d t=0 then 0 else
    coeff (d - Finsupp.single t 1) f / (d t:ℝ)

theorem timePrimitive_coeff {σ : Type*} [DecidableEq σ] (t : σ)
    (f : MvPowerSeries σ ℝ) (d : σ→₀ℕ) :
    coeff d (timePrimitive t f) =
      if d t=0 then 0 else coeff (d - Finsupp.single t 1) f / (d t:ℝ) := by
  rfl

theorem actual_formal_normal_primitive_right_inverse {σ : Type*} [DecidableEq σ]
    (t : σ) (f : MvPowerSeries σ ℝ) :
    pderiv t (timePrimitive t f)=f := by
  ext d
  rw [coeff_pderiv,timePrimitive_coeff]
  simp only [add_apply,Finsupp.single_eq_same,Nat.succ_ne_zero,ite_false,add_tsub_cancel_right]
  push_cast
  exact div_mul_cancel₀ _ (by positivity)

theorem timePrimitive_initial_plane_zero {σ : Type*} [DecidableEq σ]
    (t : σ) (f : MvPowerSeries σ ℝ) {d : σ→₀ℕ} (D : d t=0) :
    coeff d (timePrimitive t f)=0 := by rw [timePrimitive_coeff,ite_eq_left D]

theorem CoeffMajorized.timePrimitive {σ : Type*} [DecidableEq σ] {a b : MvPowerSeries σ ℝ}
    (H : CoeffMajorized a b) (t : σ) : CoeffMajorized (timePrimitive t a) (timePrimitive t b) := by
  intro d
  simp only [timePrimitive_coeff]
  split_ifs with h
  · simp
  · rw [abs_div,abs_of_nonneg (by positivity : 0≤(d t:ℝ))]
    exact div_le_div_of_nonneg_right (H _) (by positivity)

def normalWeight {σ : Type*} [DecidableEq σ] (t : σ) : σ→ℕ := Pi.single t 1

@[simp] theorem normal_weight_read {σ : Type*} [DecidableEq σ] (t : σ) (d : σ→₀ℕ) :
    Finsupp.weight (normalWeight t) d=d t :=
  Finsupp.weight_single_one_apply t d

theorem actual_formal_normal_integral_raises_agreement {σ : Type*} [DecidableEq σ]
    (t : σ) (a b : MvPowerSeries σ ℝ) (n : ℕ)
    (H : (n:ℕ∞)≤(a-b).weightedOrder (normalWeight t)) :
    (n+1:ℕ)≤(timePrimitive t a-timePrimitive t b).weightedOrder (normalWeight t) := by
  apply nat_le_weightedOrder
  intro d hd
  rw [normal_weight_read] at hd
  simp only [map_sub, timePrimitive_coeff]
  split_ifs with h
  · simp
  · have H' : coeff (d-Finsupp.single t 1) a=coeff (d-Finsupp.single t 1) b := by
      apply coeff_eq_of_lt_weightedOrder_sub (normalWeight t)
      apply lt_of_lt_of_le _ H
      rw [normal_weight_read, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_lt]
      omega
    rw [H',sub_self]

theorem actual_tangential_derivative_preserves_normal_agreement {σ : Type*} [DecidableEq σ]
    (t i : σ) (it : i≠t) (a b : MvPowerSeries σ ℝ) (n : ℕ)
    (H : (n:ℕ∞)≤(a-b).weightedOrder (normalWeight t)) :
    (n:ℕ∞)≤(pderiv i a-pderiv i b).weightedOrder (normalWeight t) := by
  apply nat_le_weightedOrder
  intro d hd
  rw [normal_weight_read] at hd
  simp only [map_sub,coeff_pderiv]
  have H' : coeff (d+Finsupp.single i 1) a=coeff (d+Finsupp.single i 1) b := by
    apply coeff_eq_of_lt_weightedOrder_sub (normalWeight t)
    apply lt_of_lt_of_le _ H
    rw [normal_weight_read, add_apply, Finsupp.single_eq_of_ne (Ne.symm it), add_zero, Nat.cast_lt]
    exact hd
  rw [H',sub_self]

private theorem pow_preserves_weighted_agreement {τ : Type*} (w : τ→ℕ)
    (a b : MvPowerSeries τ ℝ) (n : ℕ∞) (k : ℕ)
    (H : n≤(a-b).weightedOrder w) : n≤(a^k-b^k).weightedOrder w := by
  classical
  have T := le_weightedOrder_prod_sub_prod w
    (a:=fun _ : Fin k => a) (b:=fun _ : Fin k => b) (s:=Finset.univ) (fun _ _ => H)
  simpa using T

theorem actual_formal_substitution_preserves_weighted_agreement
    {σ τ : Type*} [Finite σ] [DecidableEq τ] (w : τ→ℕ)
    (f : MvPowerSeries σ ℝ) (a b : σ→MvPowerSeries τ ℝ) (n : ℕ)
    (a0 : ∀ i, constantCoeff (a i)=0) (b0 : ∀ i, constantCoeff (b i)=0)
    (H : ∀ i, (n:ℕ∞)≤(a i-b i).weightedOrder w) :
    (n:ℕ∞)≤(subst a f-subst b f).weightedOrder w := by
  classical
  let ha := hasSubst_of_constantCoeff_zero a0
  let hb := hasSubst_of_constantCoeff_zero b0
  apply nat_le_weightedOrder
  intro e he
  rw [map_sub,coeff_subst ha,coeff_subst hb,sub_eq_zero]
  congr 1
  funext d
  have P := le_weightedOrder_prod_sub_prod w
    (a:=fun i => (a i)^(d i)) (b:=fun i => (b i)^(d i)) (s:=d.support)
    (fun i _ => pow_preserves_weighted_agreement w (a i) (b i) n (d i) (H i))
  have h' : coeff e (d.prod fun i k => (a i)^k) =
      coeff e (d.prod fun i k => (b i)^k) :=
    coeff_eq_of_lt_weightedOrder_sub w ((Nat.cast_lt.mpr he).trans_le P)
  rw [h']

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.actual_formal_normal_primitive_right_inverse
#print axioms SAQG.Sections.Gravity.MaterialCK.CoeffMajorized.timePrimitive
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_formal_normal_integral_raises_agreement
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_tangential_derivative_preserves_normal_agreement
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_formal_substitution_preserves_weighted_agreement
