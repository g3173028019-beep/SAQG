import Gravity.MaterialGramProjection

/-! Analytic cofactor version of the moving finite projection. Entrywise
analyticity avoids making a matrix norm convention part of the statement. -/
open Matrix Set Filter
open scoped Topology BigOperators
namespace SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 780000

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {x : H}

def AnalyticRows {m n : Type*} (A : H→Matrix m n ℝ) (x : H) : Prop :=
  ∀ i j, AnalyticAt ℝ (fun q => A q i j) x

theorem AnalyticRows.const {m n : Type*} (A : Matrix m n ℝ) :
    AnalyticRows (fun _ : H => A) x := fun _ _ => analyticAt_const

theorem AnalyticRows.sub {m n : Type*} {A B : H→Matrix m n ℝ}
    (hA : AnalyticRows A x) (hB : AnalyticRows B x) :
    AnalyticRows (fun q => A q-B q) x := fun i j => (hA i j).sub (hB i j)

theorem AnalyticRows.mul {m n p : Type*} [Fintype n]
    {A : H→Matrix m n ℝ} {B : H→Matrix n p ℝ}
    (hA : AnalyticRows A x) (hB : AnalyticRows B x) :
    AnalyticRows (fun q => A q*B q) x := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum Finset.univ (fun k _ => (hA i k).mul (hB k j))

private theorem analytic_product {n : Type*} [DecidableEq n] (f : n→H→ℝ)
    (I : Finset n) (h : ∀ i∈I, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun q => ∏ i∈I, f i q) x := by
  induction I using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : H => (1:ℝ)) x)
  | insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem AnalyticRows.det {n : Type*} [Fintype n] [DecidableEq n]
    {A : H→Matrix n n ℝ} (hA : AnalyticRows A x) :
    AnalyticAt ℝ (fun q => (A q).det) x := by
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ => ?_
  exact analyticAt_const.mul (analytic_product (fun i q => A q (σ i) i) Finset.univ
    (fun i _ => hA (σ i) i))

theorem AnalyticRows.adjugate {n : Type*} [Fintype n] [DecidableEq n]
    {A : H→Matrix n n ℝ} (hA : AnalyticRows A x) :
    AnalyticRows (fun q => (A q).adjugate) x := by
  intro i j
  simp only [Matrix.adjugate_apply]
  let row : n→ℝ := Pi.single i 1
  have h : AnalyticRows (fun q => (A q).updateRow j row) x := by
    intro k l
    by_cases hk : k=j
    · subst k
      change AnalyticAt ℝ (fun q : H => ((A q).updateRow j row) j l) x
      simp only [Matrix.updateRow_self]
      exact analyticAt_const
    · simpa only [Matrix.updateRow_ne hk] using hA k l
  exact h.det

theorem AnalyticRows.nonsing_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : H→Matrix n n ℝ} (hA : AnalyticRows A x) (h : (A x).det≠0) :
    AnalyticRows (fun q => (A q)⁻¹) x := by
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (hA.det.inv h).mul (hA.adjugate i j)

theorem analytic_metricKernel {A : H→GramBlock} {K : H→GramControls}
    (hA : AnalyticRows A x) (hK : AnalyticRows K x) (h : (A x*K x).det≠0) :
    AnalyticRows (fun q => metricKernel (A q) (K q)) x :=
  (AnalyticRows.const 1).sub ((hK.mul ((hA.mul hK).nonsing_inv h)).mul hA)

/-- The correction can be analytic in the actual jet parameters, not
merely a continuous choice. Only the two source minors are required. -/
theorem analytic_correctedKernelPair {A : H→GramBlock} {K : H→GramControls}
    {B : H→RegisterBlock} {S : H→SeedColumns}
    (hA : AnalyticRows A x) (hK : AnalyticRows K x)
    (hB : AnalyticRows B x) (hS : AnalyticRows S x)
    (h0 : (A x*K x).det≠0) (h1 : (seedReadings (A x) (K x) (B x) (S x)).det≠0) :
    AnalyticRows (fun q => correctedKernelPair (A q) (K q) (B q) (S q)) x := by
  have hPS := (analytic_metricKernel hA hK h0).mul hS
  have hseed : AnalyticRows (fun q => seedReadings (A q) (K q) (B q) (S q)) x := hB.mul hPS
  exact hPS.mul (hseed.nonsing_inv h1)

#print axioms analytic_correctedKernelPair

end
end SAQG.Sections.Gravity.MaterialGramProjection

