import Gravity.MaterialCKFiniteAnalyticEvaluation
import Mathlib.Analysis.Analytic.ConvergenceRadius
/-! Cartesian coefficient extraction from actual real analytic Taylor
series, with a quantitative positive-radius majorant. No multivariable
coefficient extraction or absolute convergence is assumed. -/
namespace SAQG.Sections.Gravity.MaterialCK
open Finset Set Filter MvPowerSeries
open scoped BigOperators Topology NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 680000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable instance degreeFibreDecidableEq (n : ℕ) : DecidableEq (DegreeFibre ι n) := Classical.decEq _

def ckBasis (i : ι) : ι→ℝ := Pi.single i 1

def ckWordCount {n : ℕ} (w : Fin n→ι) : ι→₀ℕ := ∑ j,Finsupp.single (w j) 1
theorem ckWordCount_degree {n : ℕ} (w : Fin n→ι) : coordinateDegree (ckWordCount w)=n := by
  simp [coordinateDegree,ckWordCount,map_sum,Finsupp.weight_single]

private def countFibre {n : ℕ} (w : Fin n→ι) : DegreeFibre ι n :=
  ⟨ckWordCount w,ckWordCount_degree w⟩

def coordinateExtract (p : FormalMultilinearSeries ℝ (ι→ℝ) ℝ) : MvPowerSeries ι ℝ :=
  fun d=> ∑ w : Fin (coordinateDegree d)→ι with ckWordCount w=d,
    p (coordinateDegree d) (fun j=>ckBasis (w j))

theorem coordinate_extract_read (p : FormalMultilinearSeries ℝ (ι→ℝ) ℝ) (n : ℕ) (d : DegreeFibre ι n) :
    coeff d.1 (coordinateExtract p)=∑ w : Fin n→ι with countFibre w=d,p n (fun j=>ckBasis (w j)) := by
  rcases d with ⟨d,h⟩
  subst n
  change (∑ w : Fin (coordinateDegree d)→ι with ckWordCount w=d,_) = _
  apply Finset.sum_congr _ (fun _ _=>rfl)
  ext w
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change ckWordCount w=d ↔ countFibre w=⟨d,rfl⟩
  constructor
  · intro h; apply Subtype.ext; exact h
  · exact congrArg Subtype.val

private theorem word_monomial {n : ℕ} (w : Fin n→ι) (x : ι→ℝ) :
    (ckWordCount w).prod (fun i k=>x i^k)=∏ j,x (w j) := by
  unfold ckWordCount
  have E (s : Finset (Fin n)) :
      (∑ j∈s,Finsupp.single (w j) 1).prod (fun i k=>x i^k)=∏ j∈s,x (w j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha H =>
      rw [sum_insert ha,prod_insert ha,Finsupp.prod_add_index' (fun _=>pow_zero _) (fun _ _ _=>pow_add _ _ _),H]
      rw [Finsupp.prod_single_index (h:=fun i k=>x i^k) (pow_zero _)];simp
  exact E univ

private theorem pi_basis_expansion (x : ι→ℝ) :
    (∑ i, x i • ckBasis i)=x := by
  ext j
  simp only [Finset.sum_apply,ckBasis,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  rw [sum_eq_single j]
  · simp
  · intro k _ K;simp [Ne.symm K]
  · simp

theorem coordinate_extract_true_homogeneous (p : FormalMultilinearSeries ℝ (ι→ℝ) ℝ)
    (n : ℕ) (x : ι→ℝ) :
    actualCoordinateMultilinearSeries (coordinateExtract p) n (fun _=>x)=p n (fun _=>x) := by
  rw [actual_column_multilinear_series_diagonal]
  simp_rw [coordinate_extract_read p n,Finset.sum_mul]
  have E : ∑ d : DegreeFibre ι n,
      ∑ w : Fin n→ι with countFibre w=d,
        p n (fun j=>ckBasis (w j))*d.1.prod (fun i k=>x i^k) =
      ∑ w : Fin n→ι,p n (fun j=>ckBasis (w j))*((ckWordCount w).prod (fun i k=>x i^k)) := by
    rw [←Finset.sum_fiberwise univ countFibre]
    congr 1;funext d;apply Finset.sum_congr rfl;intro w W
    have K := congrArg Subtype.val (mem_filter.mp W).2
    change ckWordCount w=d.1 at K
    rw [K]
  rw [E];simp_rw [word_monomial]
  have H := (p n).toMultilinearMap.map_sum (fun (_ : Fin n) (i : ι)=>x i • ckBasis i)
  change p n (fun _=>∑ i,x i • ckBasis i)=∑ w : Fin n→ι,p n (fun j=>x (w j) • ckBasis (w j)) at H
  rw [pi_basis_expansion] at H
  rw [H];apply Finset.sum_congr rfl
  intro w _
  rw [(p n).map_smul_univ,smul_eq_mul,mul_comm]

private theorem basis_opnorm {n : ℕ} (w : Fin n→ι) (p : FormalMultilinearSeries ℝ (ι→ℝ) ℝ) :
    |p n (fun j=>ckBasis (w j))|≤‖p n‖ := by
  have E (j : Fin n) : ‖ckBasis (w j)‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr;intro i
    by_cases h : i=w j <;> simp [ckBasis,h]
  have H : (∏ j,‖ckBasis (w j)‖)≤1 := by
    calc
      _≤∏ _ : Fin n,(1:ℝ) := Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>E i)
      _=1 := by simp
  rw [←Real.norm_eq_abs]
  exact ((p n).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) H)

theorem coordinate_extract_abs_sum (p : FormalMultilinearSeries ℝ (ι→ℝ) ℝ) (n : ℕ) :
    (∑ d : DegreeFibre ι n, |coeff d.1 (coordinateExtract p)|) ≤ (Fintype.card ι:ℝ)^n*‖p n‖ := by
  simp_rw [coordinate_extract_read p n]
  calc
    _≤∑ d : DegreeFibre ι n,∑ w : Fin n→ι with countFibre w=d, |p n (fun j=>ckBasis (w j))| :=
      Finset.sum_le_sum fun _ _=>Finset.abs_sum_le_sum_abs _ _
    _=∑ w : Fin n→ι, |p n (fun j=>ckBasis (w j))| := Finset.sum_fiberwise univ countFibre _
    _≤∑ _ : Fin n→ι,‖p n‖ := Finset.sum_le_sum fun w _=>basis_opnorm w p
    _=_ := by simp

theorem coordinate_extract_geometric (p : FormalMultilinearSeries ℝ (ι→ℝ) ℝ) (r : ℝ≥0)
    (R : 0<r) (RR : (r:ℝ≥0∞)<p.radius) :
    ∃ C>0,∀ n : ℕ,(∑ d : DegreeFibre ι n, |coeff d.1 (coordinateExtract p)|) ≤
      C / ((r:ℝ)/(max (Fintype.card ι:ℝ) 1))^n := by
  obtain ⟨C,C₀,H⟩:=p.norm_le_div_pow_of_pos_of_lt_radius R RR
  let K:=max (Fintype.card ι:ℝ) 1
  have K₀ : 0<K:=zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C,C₀,?_⟩;intro n
  have W := coordinate_extract_abs_sum p n
  have P := pow_le_pow_left₀ (show 0≤(Fintype.card ι:ℝ) by positivity) (le_max_left (Fintype.card ι:ℝ) 1) n
  calc
    _≤K^n*(C/(r:ℝ)^n) := W.trans (mul_le_mul P (H n) (norm_nonneg _) (by positivity))
    _=_ := by rw [div_pow,div_div_eq_mul_div];ring

theorem actual_analytic_input_real_coefficients (f : (ι→ℝ)→ℝ) (F : AnalyticAt ℝ f 0) :
    ∃ p : MvPowerSeries ι ℝ, ∃ C r : ℝ,0<C ∧ 0<r ∧
      (f =ᶠ[𝓝 0] (actualCoordinateMultilinearSeries p).sum) ∧
      ∀ n : ℕ,(∑ d : DegreeFibre ι n, |coeff d.1 p|)≤C/r^n := by
  obtain ⟨p,P⟩:=F
  obtain ⟨r,r₀,rR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp P.radius_pos
  have R : 0<r:=ENNReal.coe_pos.mp r₀
  obtain ⟨C,C₀,H⟩:=coordinate_extract_geometric p r R rR
  refine ⟨coordinateExtract p,C,(r:ℝ)/(max (Fintype.card ι:ℝ) 1),C₀,div_pos R
    (zero_lt_one.trans_le (le_max_right _ _)),?_,H⟩
  filter_upwards [P.eventually_hasSum] with z S
  unfold FormalMultilinearSeries.sum
  simp_rw [coordinate_extract_true_homogeneous]
  simpa only [zero_add] using S.tsum_eq.symm

theorem actual_analytic_input_coefficient_bound (f : (ι→ℝ)→ℝ) (F : AnalyticAt ℝ f 0) :
    ∃ p : MvPowerSeries ι ℝ, ∃ C r : ℝ,0<C ∧ 0<r ∧
      (f =ᶠ[𝓝 0] (actualCoordinateMultilinearSeries p).sum) ∧
      ∀ d : ι→₀ℕ, |coeff d p|≤C/r^(coordinateDegree d) := by
  obtain ⟨p,C,r,c,R,E,B⟩:=actual_analytic_input_real_coefficients f F
  refine ⟨p,C,r,c,R,E,?_⟩;intro d
  exact (Finset.single_le_sum (f:=fun q : DegreeFibre ι (coordinateDegree d)=>|coeff q.1 p|)
    (fun _ _=>abs_nonneg _) (Finset.mem_univ ⟨d,rfl⟩)).trans (B (coordinateDegree d))
#print axioms ckWordCount_degree
#print axioms coordinate_extract_true_homogeneous
#print axioms coordinate_extract_abs_sum
#print axioms actual_analytic_input_real_coefficients
#print axioms actual_analytic_input_coefficient_bound
end
end SAQG.Sections.Gravity.MaterialCK
