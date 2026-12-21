import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Tactic

/-! The actual algebra of coefficientwise absolute majorization for
finite-dimensional formal power series normal equations. In particular,
the comparison is proved for the real MvPowerSeries substitution API,
not postulated for an abstract composition. This does not assert that a
formal recurrence converges. -/
open scoped BigOperators
open MvPowerSeries
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
noncomputable section

def CoeffMajorized {σ : Type*} (f g : MvPowerSeries σ ℝ) : Prop :=
  ∀ d, |coeff d f|≤coeff d g

theorem CoeffMajorized.upper_nonnegative
    {σ : Type*} {f g : MvPowerSeries σ ℝ} (H : CoeffMajorized f g) (d : σ→₀ℕ) :
    0≤coeff d g := (abs_nonneg _).trans (H d)

theorem CoeffMajorized.add {σ : Type*} {a b c d : MvPowerSeries σ ℝ}
    (H : CoeffMajorized a b) (K : CoeffMajorized c d) :
    CoeffMajorized (a+c) (b+d) := by
  intro i
  simp only [map_add]
  exact (abs_add_le _ _).trans (add_le_add (H i) (K i))

theorem CoeffMajorized.mul {σ : Type*} {a b c d : MvPowerSeries σ ℝ}
    (H : CoeffMajorized a b) (K : CoeffMajorized c d) :
    CoeffMajorized (a*c) (b*d) := by
  classical
  intro i
  rw [coeff_mul,coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (H p.1) (K p.2) (abs_nonneg _) (H.upper_nonnegative _)

theorem CoeffMajorized.pow {σ : Type*} {a b : MvPowerSeries σ ℝ}
    (H : CoeffMajorized a b) (n : ℕ) : CoeffMajorized (a^n) (b^n) := by
  classical
  induction n with
  | zero => intro i; simp [coeff_one,apply_ite (abs : ℝ → ℝ)]
  | succ n IH => rw [pow_succ,pow_succ]; exact IH.mul H

theorem CoeffMajorized.prod {σ α : Type*} (a b : α→MvPowerSeries σ ℝ)
    (s : Finset α) (H : ∀ i∈s, CoeffMajorized (a i) (b i)) :
    CoeffMajorized (∏ i∈s,a i) (∏ i∈s,b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i; simp [coeff_one,apply_ite (abs : ℝ → ℝ)]
  | @insert i s hi IH =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (H i (Finset.mem_insert_self _ _)).mul
      (IH fun j h => H j (Finset.mem_insert_of_mem h))

theorem CoeffMajorized.pderiv {σ : Type*} [DecidableEq σ]
    {a b : MvPowerSeries σ ℝ} (H : CoeffMajorized a b) (i : σ) :
    CoeffMajorized (pderiv i a) (pderiv i b) := by
  intro n
  rw [coeff_pderiv,coeff_pderiv,abs_mul,abs_of_nonneg (by positivity : 0≤(n i:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right (H _) (by positivity)

theorem CoeffMajorized.subst {σ τ : Type*} [Finite σ] [DecidableEq τ]
    {f g : MvPowerSeries σ ℝ} {a b : σ → MvPowerSeries τ ℝ}
    (F : CoeffMajorized f g) (A : ∀ i, CoeffMajorized (a i) (b i))
    (a0 : ∀ i, constantCoeff (a i)=0) (b0 : ∀ i, constantCoeff (b i)=0) :
    CoeffMajorized (subst a f) (subst b g) := by
  classical
  intro e
  have ha := hasSubst_of_constantCoeff_zero a0
  have hb := hasSubst_of_constantCoeff_zero b0
  rw [coeff_subst ha, coeff_subst hb]
  let L : (σ→₀ℕ)→ℝ := fun d => coeff d f • coeff e (d.prod fun i n => (a i)^n)
  let U : (σ→₀ℕ)→ℝ := fun d => coeff d g • coeff e (d.prod fun i n => (b i)^n)
  have LH : L.HasFiniteSupport := coeff_subst_finite ha f e
  have UH : U.HasFiniteSupport := coeff_subst_finite hb g e
  let s := (LH.union UH).toFinset
  change |∑ᶠ d,L d|≤∑ᶠ d,U d
  rw [finsum_eq_sum_of_support_subset L (s:=s) (by simp [s]),
    finsum_eq_sum_of_support_subset U (s:=s) (by simp [s])]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  have H : CoeffMajorized (d.prod fun i n => (a i)^n)
      (d.prod fun i n => (b i)^n) :=
    CoeffMajorized.prod _ _ d.support (fun i _ => (A i).pow (d i))
  change |coeff d f * coeff e (d.prod fun i n => (a i)^n)| ≤
    coeff d g * coeff e (d.prod fun i n => (b i)^n)
  rw [abs_mul]
  exact mul_le_mul (F d) (H e) (abs_nonneg _) (F.upper_nonnegative _)

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.CoeffMajorized.add
#print axioms SAQG.Sections.Gravity.MaterialCK.CoeffMajorized.mul
#print axioms SAQG.Sections.Gravity.MaterialCK.CoeffMajorized.pow
#print axioms SAQG.Sections.Gravity.MaterialCK.CoeffMajorized.pderiv
#print axioms SAQG.Sections.Gravity.MaterialCK.CoeffMajorized.subst
