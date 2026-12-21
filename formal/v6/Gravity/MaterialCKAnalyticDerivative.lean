import Gravity.MaterialCKSummableEvaluation
import Mathlib.Analysis.Calculus.SmoothSeries

/-! On a strict smaller coordinate box, the *actual real monomial
evaluation* differentiates to the formal multivariate derivative.
Uniform absolute convergence and the exponent reindex are explicit. -/
open Finset Set
open scoped BigOperators NNReal ENNReal
open MvPowerSeries
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private theorem mono_coordinate_factor (d : σ→₀ℕ) (x : σ→ℝ) (i : σ) :
    actualCKMonomial d x = x i^(d i) * ∏ j ∈ Finset.univ.erase i,x j^(d j) := by
  rw [actualCKMonomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm

private def monoDerivativeTerm (f : MvPowerSeries σ ℝ) (i : σ)
    (d : σ→₀ℕ) (x : σ→ℝ) : ℝ :=
  coeff d f * (d i:ℝ) * actualCKMonomial (d-Finsupp.single i 1) x

private theorem actual_ck_term_hasDerivAt (f : MvPowerSeries σ ℝ)
    (i : σ) (d : σ→₀ℕ) (x : σ→ℝ) (s : ℝ) :
    HasDerivAt (fun z => coeff d f * actualCKMonomial d (Function.update x i z))
      (monoDerivativeTerm f i d (Function.update x i s)) s := by
  let K := ∏ j ∈ Finset.univ.erase i,x j^(d j)
  have A (z : ℝ) : coeff d f * actualCKMonomial d (Function.update x i z) =
      (coeff d f) * (z^(d i) * K) := by
    rw [mono_coordinate_factor,Function.update_self]
    congr 2
    exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have D := (((hasDerivAt_id s).pow (d i)).mul_const K).const_mul (coeff d f)
  have E : monoDerivativeTerm f i d (Function.update x i s) =
      coeff d f * ((d i:ℝ)*s^(d i-1)*K) := by
    unfold monoDerivativeTerm
    rw [mono_coordinate_factor,Function.update_self,Finsupp.tsub_apply,Finsupp.single_eq_same]
    have B : (∏ j ∈ Finset.univ.erase i,
        Function.update x i s j ^ (d-Finsupp.single i 1 : σ→₀ℕ) j)=K := by
      apply Finset.prod_congr rfl
      intro j hj
      have J := Finset.ne_of_mem_erase hj
      rw [Function.update_of_ne J,Finsupp.tsub_apply,Finsupp.single_eq_of_ne J,Nat.sub_zero]
    rw [B]
    ring
  rw [E]
  simp only [id_eq, mul_one] at D
  exact D.congr_of_eventuallyEq (Filter.Eventually.of_forall A)

omit [DecidableEq σ] in
private theorem ck_coordinateDegree_as_sum (d : σ→₀ℕ) :
    coordinateDegree d = ∑ j : σ,d j := by
  simp [coordinateDegree,Finsupp.weight_apply,Finsupp.sum_fintype]

omit [DecidableEq σ] in
private theorem ck_derivative_term_dominated
    (f : MvPowerSeries σ ℝ) (i : σ) (d : σ→₀ℕ) (x : σ→ℝ)
    {r ρ : ℝ} (eρ : ρ = r/2) (ρp : 0<ρ) (X : ∀ j,|x j|≤ρ) :
    |monoDerivativeTerm f i d x|≤(|coeff d f| *r^coordinateDegree d)/ρ := by
  have rp : 0<r := by linarith
  by_cases z : d i=0
  · simp [monoDerivativeTerm,z]
    positivity
  have Ex : coordinateDegree (d-Finsupp.single i 1)+1=coordinateDegree d := by
    have d1 : coordinateDegree (Finsupp.single i 1 : σ→₀ℕ)=1 := by
      simp [coordinateDegree,Finsupp.weight_single]
    calc
      _ = coordinateDegree ((d-Finsupp.single i 1)+Finsupp.single i 1) :=
        (congrArg (coordinateDegree (d-Finsupp.single i 1)+·) d1.symm).trans
          (coordinateDegree_add _ _).symm
      _ = _ := congrArg coordinateDegree (Finsupp.sub_add_single_one_cancel z)
  have N : d i≤coordinateDegree d := by
    rw [ck_coordinateDegree_as_sum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
  have N2 : (d i:ℝ) ≤ (2:ℝ)^coordinateDegree d := by
    exact_mod_cast N.trans (Nat.lt_two_pow_self (n:=coordinateDegree d)).le
  unfold monoDerivativeTerm
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (d i:ℝ) from Nat.cast_nonneg _),le_div_iff₀ ρp]
  calc
    _ ≤ ((|coeff d f| *(d i:ℝ))*ρ^coordinateDegree (d-Finsupp.single i 1))*ρ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (actual_ck_monomial_abs_bound _ x ρp.le X) (by positivity)) ρp.le
    _ = (|coeff d f| *(d i:ℝ))*ρ^coordinateDegree d := by rw [mul_assoc,← pow_succ,Ex]
    _ ≤ (|coeff d f| *(2:ℝ)^coordinateDegree d)*ρ^coordinateDegree d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left N2 (abs_nonneg _)) (by positivity)
    _ = |coeff d f| *r^coordinateDegree d := by rw [mul_assoc,← mul_pow, show 2*ρ=r by linarith]

private def ckPositiveExponentEquiv (i : σ) :
    (σ→₀ℕ) ≃ {d : σ→₀ℕ // d i≠0} where
  toFun d := ⟨d+Finsupp.single i 1,by simp⟩
  invFun d := d.1-Finsupp.single i 1
  left_inv d := add_tsub_cancel_right d (Finsupp.single i 1)
  right_inv d := Subtype.ext (Finsupp.sub_add_single_one_cancel d.2)

omit [Fintype σ] [DecidableEq σ] in
private theorem actual_ck_tsum_derivative_terms (f : MvPowerSeries σ ℝ)
    (i : σ) (x : σ→ℝ) :
    (∑' d : σ→₀ℕ, monoDerivativeTerm f i d x) = actualCKEval (pderiv i f) x := by
  classical
  have S : Function.support (fun d => monoDerivativeTerm f i d x) ⊆ {d : σ→₀ℕ | d i≠0} := by
    intro d hd z
    exact hd (by simp [monoDerivativeTerm,z])
  calc
    _ = ∑' d : {d : σ→₀ℕ // d i≠0}, monoDerivativeTerm f i d.1 x :=
      (tsum_subtype_eq_of_support_subset S).symm
    _ = ∑' e : σ→₀ℕ, monoDerivativeTerm f i (e+Finsupp.single i 1) x :=
      ((ckPositiveExponentEquiv i).tsum_eq (fun d => monoDerivativeTerm f i d.1 x)).symm
    _ = _ := by
      apply tsum_congr
      intro d
      simp [monoDerivativeTerm,coeff_pderiv,add_tsub_cancel_right]

omit [DecidableEq σ] in
theorem actual_ck_eval_formal_derivative_abs_summable
    (r : ℝ≥0) (r0 : 0<r) (f : MvPowerSeries σ ℝ)
    (S : Summable (fun d : σ→₀ℕ => |coeff d f| *(r:ℝ)^coordinateDegree d))
    (i : σ) (x : σ→ℝ) (X : ∀ j, |x j|≤(r:ℝ)/2) :
    Summable (fun d : σ→₀ℕ => |coeff d (pderiv i f)*actualCKMonomial d x|) := by
  let ρ : ℝ := (r:ℝ)/2
  have ρp : 0<ρ := half_pos (show 0<(r:ℝ) from r0)
  have B : Summable (fun d : σ→₀ℕ => |coeff d f| *(r:ℝ)^coordinateDegree d/ρ) := S.div_const _
  let g : (σ→₀ℕ) → σ→₀ℕ := fun d => d+Finsupp.single i 1
  have In : Function.Injective g := fun _ _ h => add_right_cancel h
  have W := B.comp_injective In
  apply W.of_norm_bounded
  intro d
  rw [Real.norm_eq_abs,abs_abs]
  have E : monoDerivativeTerm f i (d+Finsupp.single i 1) x =
      coeff d (pderiv i f)*actualCKMonomial d x := by
    simp [monoDerivativeTerm,coeff_pderiv,add_tsub_cancel_right]
  rw [← E]
  exact ck_derivative_term_dominated f i _ x rfl ρp X

theorem actual_ck_eval_partial_eq_formal_derivative
    (r : ℝ≥0) (r0 : 0<r) (f : MvPowerSeries σ ℝ)
    (S : Summable (fun d : σ→₀ℕ => |coeff d f| *(r:ℝ)^coordinateDegree d))
    (i : σ) (x : σ→ℝ) (X : ∀ j, |x j|<(r:ℝ)/2) :
    HasDerivAt (fun s => actualCKEval f (Function.update x i s))
      (actualCKEval (pderiv i f) x) (x i) := by
  let ρ : ℝ := (r:ℝ)/2
  have ρp : 0<ρ := half_pos (show 0<(r:ℝ) from r0)
  let I : Set ℝ := Ioo (-ρ) ρ
  have XI : x i ∈ I := abs_lt.1 (X i)
  let B := fun d : σ→₀ℕ => (|coeff d f| *(r:ℝ)^coordinateDegree d)/ρ
  have Bs : Summable B := S.div_const ρ
  let L := fun (d : σ→₀ℕ) (s : ℝ) => coeff d f * actualCKMonomial d (Function.update x i s)
  let V := fun (d : σ→₀ℕ) (s : ℝ) => monoDerivativeTerm f i d (Function.update x i s)
  have U (s : ℝ) (hs : s∈I) (j : σ) : |Function.update x i s j|≤ρ := by
    by_cases J : j=i
    · subst j
      simpa only [Function.update_self] using (abs_lt.2 hs).le
    · rw [Function.update_of_ne J]
      exact (X j).le
  have VB (d : σ→₀ℕ) (s : ℝ) (hs : s∈I) : ‖V d s‖ ≤ B d := by
    rw [Real.norm_eq_abs]
    exact ck_derivative_term_dominated f i d _ rfl ρp (U s hs)
  have Ls : Summable (fun d => L d (x i)) := by
    apply S.of_norm_bounded
    intro d
    rw [Real.norm_eq_abs,abs_mul]
    refine mul_le_mul_of_nonneg_left (actual_ck_monomial_abs_bound _ _ (by positivity) ?_) (abs_nonneg _)
    exact fun j => (U (x i) XI j).trans (by dsimp [ρ]; linarith [show (0:ℝ)≤(r:ℝ) from r0.le])
  have D := hasDerivAt_tsum_of_isPreconnected Bs isOpen_Ioo (convex_Ioo ..).isPreconnected
    (fun d s _ => actual_ck_term_hasDerivAt f i d x s) VB XI Ls XI
  have Last : (∑' d, V d (x i))=actualCKEval (pderiv i f) x := by
    dsimp only [V]
    rw [Function.update_eq_self,actual_ck_tsum_derivative_terms]
  rw [← Last]
  exact D

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.actual_ck_eval_partial_eq_formal_derivative
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_ck_eval_formal_derivative_abs_summable
