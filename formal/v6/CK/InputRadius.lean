import CK.ClosedInputInterface
import Gravity.MaterialCKSummableEvaluation
import Gravity.MaterialCKRealEvaluationAlgebra
/-! A quantitative common absolute-evaluation radius for the normalized
analytical coefficients. Finite-coordinate degree fibres inject into
ordered coordinate words, giving the only dimension cost. -/
namespace SAQG.Sections.Gravity.MaterialCK
open Finset Filter MvPowerSeries
open scoped Topology NNReal BigOperators
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 720000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem slots_list (n : ℕ) (d : DegreeFibre ι n) :
    List.ofFn (monomialLinearSlots d)=d.1.toMultiset.toList := by
  rw [←List.ofFn_get d.1.toMultiset.toList]
  exact (List.ofFn_congr (real_monomial_degree_length d) _).symm

theorem degree_fibre_card_le_words (n : ℕ) : Fintype.card (DegreeFibre ι n) ≤ Fintype.card ι ^ n := by
  calc
    _≤Fintype.card (Fin n→ι) := by
      apply Fintype.card_le_of_injective (fun d : DegreeFibre ι n=>monomialLinearSlots d)
      intro a b E
      have K := congrArg List.ofFn E
      rw [slots_list,slots_list] at K
      have J := congrArg (fun l : List ι=>(l:Multiset ι)) K
      simp only [Multiset.coe_toList] at J
      apply Subtype.ext;ext i
      exact (Finsupp.count_toMultiset a.1 i).symm.trans ((congrArg (Multiset.count i) J).trans (Finsupp.count_toMultiset b.1 i))
    _=_ := by simp

private def byDegree : (Σ n : ℕ,DegreeFibre ι n) ≃ (ι→₀ℕ) where
  toFun d:=d.2.1
  invFun d:=⟨coordinateDegree d,⟨d,rfl⟩⟩
  left_inv := by rintro ⟨n,d,H⟩;subst n;rfl
  right_inv _:=rfl

/-- The radius depends only on cardinality, not on the analytic input
family or the common bound C. -/
theorem bounded_input_coeff_common_abs_radius (p : MvPowerSeries ι ℝ) (C : ℝ) (C₀ : 0≤C)
    (H : ∀ d : ι→₀ℕ,|coeff d p|≤C) :
    ckAbsAt (fun _ : ι=>1/(2*max (Fintype.card ι:ℝ) 1)) p := by
  classical
  let k:=max (Fintype.card ι:ℝ) 1
  have k₀ : 0<k:=zero_lt_one.trans_le (le_max_right _ _)
  let r:ℝ:=1/(2*k)
  have R : 0<r:=by positivity
  let rr : ℝ≥0:=⟨r,R.le⟩
  change Summable (fun d : ι→₀ℕ=>‖ckTermAt (fun _ : ι=>r) p d‖)
  have A : Summable (fun d : ι→₀ℕ=>|coeff d p| *r^coordinateDegree d) := by
    apply (byDegree.summable_iff).mp
    apply (summable_sigma_of_nonneg (fun _=>mul_nonneg (abs_nonneg _) (pow_nonneg R.le _))).mpr
    refine ⟨fun _=>(hasSum_fintype _).summable,?_⟩
    have G : Summable (fun n : ℕ=>C*(1/2:ℝ)^n) :=
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left C
    apply G.of_nonneg_of_le (fun _=>tsum_nonneg (fun _=>mul_nonneg (abs_nonneg _) (pow_nonneg R.le _)))
    intro n;rw [tsum_fintype]
    have J : (Fintype.card (DegreeFibre ι n):ℝ)≤k^n := by
      have Q : (Fintype.card (DegreeFibre ι n):ℝ)≤(Fintype.card ι:ℝ)^n := by
        exact_mod_cast degree_fibre_card_le_words (ι:=ι) n
      exact Q.trans (pow_le_pow_left₀ (by positivity) (le_max_left _ _) n)
    calc
      _≤∑ _ : DegreeFibre ι n,C*r^n := by
        apply Finset.sum_le_sum;intro a _
        change |coeff a.1 p| * r^coordinateDegree a.1≤C*r^n
        rw [a.property];exact mul_le_mul_of_nonneg_right (H a.1) (by positivity)
      _≤k^n*(C*r^n) := by
        simp only [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right J (by positivity)
      _=C*(1/2)^n := by
        have K : k*r=1/2 := by unfold r;field_simp [k₀.ne']
        rw [←K,mul_pow];ring
  have T := actual_ck_eval_monomials_abs_summable rr p A (fun _ : ι=>r) (fun _=>by change |r|≤r;rw [abs_of_pos R])
  simpa only [ckTermAt,ckMonomialAt,actualCKMonomial,Real.norm_eq_abs] using T
#print axioms degree_fibre_card_le_words
#print axioms bounded_input_coeff_common_abs_radius
end
end SAQG.Sections.Gravity.MaterialCK
