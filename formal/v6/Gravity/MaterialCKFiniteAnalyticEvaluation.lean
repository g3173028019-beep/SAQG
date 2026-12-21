import Gravity.MaterialCKCoefficientComparison
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Finsupp.Multiset

/-! One rigorous bridge from an ordinary multivariate formal series to
an actual analytic function on finite-coordinate real space. A bound
by an absolutely summable majorant in total degree yields a true
Mathlib FormalMultilinearSeries with positive radius. No coefficient
is assumed already to be a Taylor derivative of an existing function. -/
open Finset
open scoped BigOperators NNReal ENNReal
open MvPowerSeries
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

def coordinateDegree {σ : Type*} (d : σ→₀ℕ) : ℕ :=
  Finsupp.weight (fun _ => 1) d

def DegreeFibre (σ : Type*) (n : ℕ) :=
  {d : σ→₀ℕ // coordinateDegree d=n}

noncomputable instance degreeFibreFintype (σ : Type*) [Finite σ] (n : ℕ) :
    Fintype (DegreeFibre σ n) :=
  (Finsupp.finite_of_nat_weight_eq (fun _ : σ => 1) (fun _ => one_ne_zero) n).fintype

theorem real_monomial_degree_length {σ : Type*} {n : ℕ} (d : DegreeFibre σ n) :
    d.1.toMultiset.toList.length = n := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  have dE := d.property
  simpa [coordinateDegree,Finsupp.weight_apply,Function.id_def] using dE

def monomialLinearSlots {σ : Type*} {n : ℕ} (d : DegreeFibre σ n) (i : Fin n) : σ :=
  d.1.toMultiset.toList.get (Fin.cast (real_monomial_degree_length d).symm i)

def realFiniteMonomialMultilinear {σ : Type*} [Fintype σ] {n : ℕ} (d : DegreeFibre σ n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => σ→ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj (monomialLinearSlots d i))

theorem realFiniteMonomialMultilinear_norm_le {σ : Type*} [Fintype σ] {n : ℕ}
    (d : DegreeFibre σ n) : ‖realFiniteMonomialMultilinear d‖≤1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
  intro x
  change ‖(List.ofFn (fun i => x i (monomialLinearSlots d i))).prod‖ ≤ _
  rw [List.prod_ofFn, norm_prod,one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm _ _)

theorem realFiniteMonomialMultilinear_diagonal {σ : Type*} [Fintype σ] {n : ℕ}
    (d : DegreeFibre σ n) (x : σ→ℝ) :
    realFiniteMonomialMultilinear d (fun _ => x)=d.1.prod (fun i m => x i^m) := by
  change (List.ofFn (fun i => x (monomialLinearSlots d i))).prod = _
  have E : List.ofFn (monomialLinearSlots d) = d.1.toMultiset.toList := by
    rw [← List.ofFn_get d.1.toMultiset.toList]
    exact (List.ofFn_congr (real_monomial_degree_length d) _).symm
  rw [List.ofFn_comp',E]
  change (d.1.toMultiset.toList.map x).prod = _
  rw [← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList,Finsupp.toMultiset_map,Finsupp.prod_toMultiset]
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

def actualCoordinateMultilinearSeries {σ : Type*} [Fintype σ]
    (f : MvPowerSeries σ ℝ) : FormalMultilinearSeries ℝ (σ→ℝ) ℝ :=
  fun n => ∑ d : DegreeFibre σ n, coeff d.1 f • realFiniteMonomialMultilinear d

theorem actual_column_multilinear_series_diagonal {σ : Type*} [Fintype σ]
    (f : MvPowerSeries σ ℝ) (n : ℕ) (x : σ→ℝ) :
    actualCoordinateMultilinearSeries f n (fun _ => x) =
      ∑ d : DegreeFibre σ n, coeff d.1 f * d.1.prod (fun i m => x i ^ m) := by
  simp [actualCoordinateMultilinearSeries,realFiniteMonomialMultilinear_diagonal,smul_eq_mul]

theorem actual_coordinate_series_bound {σ : Type*} [Fintype σ]
    (f : MvPowerSeries σ ℝ) (n : ℕ) :
    ‖actualCoordinateMultilinearSeries f n‖ ≤ ∑ d : DegreeFibre σ n, |coeff d.1 f| := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (realFiniteMonomialMultilinear_norm_le d)

theorem actual_dominated_multivariate_series_has_analytic_evaluation
    {σ : Type*} [Fintype σ] (f g : MvPowerSeries σ ℝ) (H : CoeffMajorized f g)
    (r : ℝ≥0) (r0 : 0<r)
    (S : Summable (fun n : ℕ => (∑ d : DegreeFibre σ n, coeff d.1 g) * (r:ℝ)^n)) :
    AnalyticAt ℝ (actualCoordinateMultilinearSeries f).sum (0 : σ→ℝ) ∧
    (r:ℝ≥0∞) ≤ (actualCoordinateMultilinearSeries f).radius := by
  have HH (n : ℕ) : ‖actualCoordinateMultilinearSeries f n‖ ≤
      ∑ d : DegreeFibre σ n, coeff d.1 g :=
    (actual_coordinate_series_bound f n).trans (Finset.sum_le_sum fun d _ => H d.1)
  have R : (r:ℝ≥0∞) ≤ (actualCoordinateMultilinearSeries f).radius := by
    apply FormalMultilinearSeries.le_radius_of_summable
    apply S.of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (HH n) (by positivity)
  refine ⟨(FormalMultilinearSeries.hasFPowerSeriesOnBall _
    ((ENNReal.coe_pos.2 r0).trans_le R)).analyticAt,R⟩

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.realFiniteMonomialMultilinear_diagonal
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_column_multilinear_series_diagonal
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_dominated_multivariate_series_has_analytic_evaluation
