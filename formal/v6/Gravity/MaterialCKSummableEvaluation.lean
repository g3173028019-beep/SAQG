import Gravity.MaterialCKFormalConvergence

/-! The finite ENNReal mass of the exact common upper controls both
the pointwise absolutely convergent monomial eval and its grouping
into a genuine real analytic formal multilinear series. -/
open Finset
open scoped BigOperators ENNReal NNReal
open MvPowerSeries
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

variable {σ : Type*} [Fintype σ]

def actualCKMonomial (d : σ→₀ℕ) (x : σ→ℝ) : ℝ :=
  d.prod fun i n => x i^n

def actualCKEval (f : MvPowerSeries σ ℝ) (x : σ→ℝ) : ℝ :=
  ∑' d : σ→₀ℕ, coeff d f * actualCKMonomial d x

def coordinateDegreeSigma : (σ→₀ℕ) ≃ Σ n, DegreeFibre σ n where
  toFun d := ⟨coordinateDegree d,⟨d,rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := by rintro ⟨n,d,h⟩; subst n; rfl

omit [Fintype σ] in
theorem actual_ck_mass_summable (r : ℝ≥0) (f g : MvPowerSeries σ ℝ)
    (H : CoeffMajorized f g) (M : coeffMass r g<∞) :
    Summable (fun d : σ→₀ℕ => |coeff d f| *(r:ℝ)^coordinateDegree d) := by
  let a := fun d : σ→₀ℕ => |coeff d f| *(r:ℝ)^coordinateDegree d
  have B (d : σ→₀ℕ) : ENNReal.ofReal (a d) ≤
      ENNReal.ofReal (coeff d g)*(r:ℝ≥0∞)^coordinateDegree d := by
    dsimp [a]
    rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_coe_nnreal]
    gcongr
    exact H d
  have E := ENNReal.summable_toReal (f:=fun d => ENNReal.ofReal (a d))
    (((tsum_le_tsum B).trans_lt M).ne)
  have K (d : σ→₀ℕ) : (ENNReal.ofReal (a d)).toReal = a d :=
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (by positivity))
  simpa only [K] using E

theorem actual_ck_mass_grouped_summable (r : ℝ≥0) (g : MvPowerSeries σ ℝ)
    (G : CoeffNonnegative g) (M : coeffMass r g<∞) :
    Summable (fun n : ℕ => (∑ d : DegreeFibre σ n, coeff d.1 g)*(r:ℝ)^n) := by
  let k := fun n : ℕ => (∑ d : DegreeFibre σ n, coeff d.1 g)*(r:ℝ)^n
  have kn (n : ℕ) : 0≤k n := mul_nonneg (Finset.sum_nonneg fun d _ => G d.1) (by positivity)
  have E (n : ℕ) : ENNReal.ofReal (k n) =
      ∑' d : DegreeFibre σ n, ENNReal.ofReal (coeff d.1 g)*(r:ℝ≥0∞)^coordinateDegree d.1 := by
    unfold k
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun d _ => G d.1),
      ENNReal.ofReal_sum_of_nonneg (fun d _ => G d.1), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_coe_nnreal, Finset.sum_mul, tsum_fintype]
    exact Finset.sum_congr rfl (fun d _ => by rw [d.2])
  have A : (∑' n, ENNReal.ofReal (k n)) = coeffMass r g := by
    calc
      _ = ∑' n, ∑' d : DegreeFibre σ n,
          ENNReal.ofReal (coeff d.1 g)*(r:ℝ≥0∞)^coordinateDegree d.1 := tsum_congr E
      _ = ∑' p : Σ n, DegreeFibre σ n,
          ENNReal.ofReal (coeff p.2.1 g)*(r:ℝ≥0∞)^coordinateDegree p.2.1 :=
        (tsum_sigma' (fun p : Σ n, DegreeFibre σ n =>
          ENNReal.ofReal (coeff p.2.1 g)*(r:ℝ≥0∞)^coordinateDegree p.2.1)).symm
      _ = coeffMass r g := ((coordinateDegreeSigma (σ:=σ)).tsum_eq _).symm
  simpa only [ENNReal.toReal_ofReal (kn _)] using
    ENNReal.summable_toReal (f:=fun n => ENNReal.ofReal (k n)) (A.trans_ne M.ne)

omit [Fintype σ] in
theorem actual_ck_monomial_abs_bound (d : σ→₀ℕ) (x : σ→ℝ)
    {R : ℝ} (_hR : 0≤R) (X : ∀ i, |x i|≤R) :
    |actualCKMonomial d x|≤R^coordinateDegree d := by
  unfold actualCKMonomial
  rw [Finsupp.prod,Finset.abs_prod]
  simp only [abs_pow]
  calc
    _ ≤ ∏ i∈d.support, R^(d i) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => pow_le_pow_left₀ (abs_nonneg _) (X i) _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]; simp [coordinateDegree,Finsupp.weight_apply,Finsupp.sum]

omit [Fintype σ] in
theorem actual_ck_eval_monomials_abs_summable (r : ℝ≥0) (f : MvPowerSeries σ ℝ)
    (S : Summable (fun d : σ→₀ℕ => |coeff d f| *(r:ℝ)^coordinateDegree d))
    (x : σ→ℝ) (X : ∀ i, |x i|≤(r:ℝ)) :
    Summable (fun d : σ→₀ℕ => |coeff d f*actualCKMonomial d x|) := by
  apply S.of_norm_bounded
  intro d
  rw [Real.norm_eq_abs,abs_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (actual_ck_monomial_abs_bound d x (by positivity) X) (abs_nonneg _)

theorem actual_ck_eval_eq_analytic_series (r : ℝ≥0) (f : MvPowerSeries σ ℝ)
    (S : Summable (fun d : σ→₀ℕ => |coeff d f| *(r:ℝ)^coordinateDegree d))
    (x : σ→ℝ) (X : ∀ i, |x i|≤(r:ℝ)) :
    actualCKEval f x = (actualCoordinateMultilinearSeries f).sum x := by
  let h := fun d : σ→₀ℕ => coeff d f*actualCKMonomial d x
  have SH : Summable h := (actual_ck_eval_monomials_abs_summable r f S x X).of_norm_bounded
    (fun d => (Real.norm_eq_abs (h d)).le)
  have B : Summable (fun p : Σ n, DegreeFibre σ n => h p.2.1) :=
    (coordinateDegreeSigma (σ:=σ)).summable_iff.mp SH
  change (∑' d,h d) = ∑' n, actualCoordinateMultilinearSeries f n (fun _ => x)
  calc
    _ = ∑' p : Σ n, DegreeFibre σ n,h p.2.1 := (coordinateDegreeSigma (σ:=σ)).tsum_eq _
    _ = ∑' n, ∑' d : DegreeFibre σ n, h d.1 := B.tsum_sigma' (fun _ => (hasSum_fintype _).summable)
    _ = _ := tsum_congr fun n => by rw [tsum_fintype, actual_column_multilinear_series_diagonal]; rfl

theorem actual_ck_dominated_series_genuinely_analytic (r : ℝ≥0) (r0 : 0<r)
    (f g : MvPowerSeries σ ℝ) (H : CoeffMajorized f g) (M : coeffMass r g<∞) :
    AnalyticAt ℝ (actualCKEval f) (0 : σ→ℝ) ∧
    Summable (fun d : σ→₀ℕ => |coeff d f| *(r:ℝ)^coordinateDegree d) := by
  have S := actual_ck_mass_summable r f g H M
  have A := (actual_dominated_multivariate_series_has_analytic_evaluation f g H r r0
    (actual_ck_mass_grouped_summable r g H.upper_nonnegative M)).1
  refine ⟨A.congr ?_,S⟩
  filter_upwards [Metric.ball_mem_nhds (0 : σ→ℝ) (show 0<(r:ℝ) from r0)] with x X
  have C : ∀ i, |x i|≤(r:ℝ) := by
    intro i
    rw [Metric.mem_ball,dist_zero_right] at X
    exact ((Real.norm_eq_abs (x i)).symm ▸ (norm_le_pi_norm x i)).trans X.le
  exact (actual_ck_eval_eq_analytic_series r f S x C).symm

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.actual_ck_mass_summable
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_ck_mass_grouped_summable
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_ck_eval_eq_analytic_series
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_ck_dominated_series_genuinely_analytic
