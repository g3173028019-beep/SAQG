import CK.InputTaylor
import Gravity.MaterialCKCoupledUpper
/-! One common positive rescaling for a finite family of actual analytic
input functions. The coefficients are controlled without losing the
identification with the genuine evaluated analytic functions. -/
namespace SAQG.Sections.Gravity.MaterialCK
open Finset Filter Set MvPowerSeries
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem uniform_rescale_coeff (p : MvPowerSeries ι ℝ) (s : ℝ) (d : ι→₀ℕ) :
    coeff d (MvPowerSeries.rescale (fun _ : ι=>s) p)=s^(coordinateDegree d)*coeff d p := by
  rw [coeff_rescale]; congr 1
  simp only [coordinateDegree,Finsupp.weight_apply,Finsupp.prod,Finsupp.sum,
    Finset.prod_pow_eq_pow_sum,nsmul_eq_mul,mul_one] <;> simp

private theorem scale_monomial (x : ι→ℝ) (s : ℝ) (d : ι→₀ℕ) :
    d.prod (fun i m=>(s•x : ι→ℝ) i ^ m)=s^(coordinateDegree d)*d.prod (fun i m=>x i ^ m) := by
  simp only [coordinateDegree,Finsupp.weight_apply,Finsupp.prod,Finsupp.sum,Pi.smul_apply,smul_eq_mul,
    mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,nsmul_eq_mul,mul_one] <;> simp

theorem evaluation_commutes_uniform_rescale (p : MvPowerSeries ι ℝ) (s : ℝ) (x : ι→ℝ) :
    (actualCoordinateMultilinearSeries (MvPowerSeries.rescale (fun _=>s) p)).sum x =
      (actualCoordinateMultilinearSeries p).sum (s•x) := by
  unfold FormalMultilinearSeries.sum
  congr 1;funext n
  simp only [actual_column_multilinear_series_diagonal]
  apply Finset.sum_congr rfl;intro d _
  rw [uniform_rescale_coeff,scale_monomial];ring

theorem scaled_coefficient_bound (p : MvPowerSeries ι ℝ) {s r C : ℝ} (S : 0<s) (R : s≤r) (C₀ : 0≤C)
    (H : ∀ d : ι→₀ℕ, |coeff d p|≤C/r^(coordinateDegree d)) :
    ∀ d : ι→₀ℕ, |coeff d (MvPowerSeries.rescale (fun _=>s) p)|≤C := by
  intro d
  rw [uniform_rescale_coeff,abs_mul,abs_of_nonneg (by positivity : 0≤s^coordinateDegree d)]
  have R₀ := S.trans_le R
  have T := pow_le_pow_left₀ S.le R (coordinateDegree d)
  calc
    _≤r^coordinateDegree d*(C/r^coordinateDegree d) :=
      mul_le_mul T (H d) (abs_nonneg _) (by positivity)
    _=C := by field_simp [R₀.ne']

/-- All coefficients of all functions can use the same real closed
majorant constant after one real shared positive input rescaling. -/
theorem finite_analytic_input_shared_rescale {I : Type*} [Fintype I] [Nonempty I]
    (f : I→(ι→ℝ)→ℝ) (A : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ P : I→MvPowerSeries ι ℝ, ∃ C s : ℝ, 0<C ∧ 0<s ∧
      ∀ i : I, ((fun x=>f i (s•x)) =ᶠ[𝓝 0] (actualCoordinateMultilinearSeries (P i)).sum) ∧
        (∀ d : ι→₀ℕ, |coeff d (P i)|≤C) := by
  classical
  choose p C R C₀ R₀ H B using fun i=>actual_analytic_input_coefficient_bound (f i) (A i)
  let s:=(Finset.univ : Finset I).inf' Finset.univ_nonempty R
  let c:=1+∑ i,C i
  have S : 0<s := (Finset.lt_inf'_iff _).mpr (fun i _=>R₀ i)
  have c₀ : 0<c := by
    have NN : 0≤∑ i,C i:=Finset.sum_nonneg (fun i _=>(C₀ i).le)
    dsimp [c];linarith
  refine ⟨fun i=>MvPowerSeries.rescale (fun _=>s) (p i),c,s,c₀,S,?_⟩
  intro i
  have T : Tendsto (fun x : ι→ℝ=>s•x) (𝓝 0) (𝓝 0) := by
    have E : Continuous (fun x : ι→ℝ=>s•x) := continuous_const_smul s
    simpa only [smul_zero] using (E.continuousAt (x:=0)).tendsto
  have W : ∀ᶠ x in 𝓝 (0:ι→ℝ),f i (s•x)=(actualCoordinateMultilinearSeries (p i)).sum (s•x) :=
    T.eventually (show ∀ᶠ x in 𝓝 (0:ι→ℝ),f i x=(actualCoordinateMultilinearSeries (p i)).sum x from H i)
  constructor
  · exact W.mono fun x J=>J.trans (evaluation_commutes_uniform_rescale (p i) s x).symm
  · intro d
    have L : C i≤c := by
      have B₀ : C i≤∑ i,C i :=
        Finset.single_le_sum (f:=C) (fun j _=>(C₀ j).le) (Finset.mem_univ i)
      dsimp [c];linarith
    exact (scaled_coefficient_bound (p i) S (inf'_le R (Finset.mem_univ i)) (C₀ i).le (B i) d).trans L
#print axioms uniform_rescale_coeff
#print axioms evaluation_commutes_uniform_rescale
#print axioms finite_analytic_input_shared_rescale
end
end SAQG.Sections.Gravity.MaterialCK
