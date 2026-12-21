import Gravity.MaterialCKFiniteAnalyticEvaluation
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! Absolute real evaluation of the same formal series used for the coupled
Cauchy majorant. This is not the adic-only evaluation of the formal ring. -/
open Finset MvPowerSeries
open scoped BigOperators
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

variable {σ : Type*}

def ckMonomialAt (x : σ → ℝ) (d : σ →₀ ℕ) : ℝ :=
  d.prod (fun i m => x i ^ m)

def ckTermAt (x : σ → ℝ) (f : MvPowerSeries σ ℝ) (d : σ →₀ ℕ) : ℝ :=
  coeff d f * ckMonomialAt x d

def ckAbsAt (x : σ → ℝ) (f : MvPowerSeries σ ℝ) : Prop :=
  Summable fun d => ‖ckTermAt x f d‖

def ckEvalAt (x : σ → ℝ) (f : MvPowerSeries σ ℝ) : ℝ :=
  ∑' d, ckTermAt x f d

theorem ckMonomialAt_add (x : σ → ℝ) (a b : σ →₀ ℕ) :
    ckMonomialAt x (a + b) = ckMonomialAt x a * ckMonomialAt x b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem ckTermAt_mul [DecidableEq σ] (x : σ → ℝ) (f g : MvPowerSeries σ ℝ) (d : σ →₀ ℕ) :
    ckTermAt x (f * g) d =
      ∑ ab ∈ antidiagonal d, ckTermAt x f ab.1 * ckTermAt x g ab.2 := by
  classical
  rw [ckTermAt, coeff_mul, sum_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  rw [← Finset.mem_antidiagonal.mp hab, ckMonomialAt_add]
  unfold ckTermAt
  ring

private theorem ck_norm_convolution {A : Type*} [AddCommMonoid A] [HasAntidiagonal A]
    (f g h : A → ℝ) (hf : Summable fun a => ‖f a‖) (hg : Summable fun a => ‖g a‖)
    (hh : ∀ a, h a = ∑ ab ∈ antidiagonal a, f ab.1 * g ab.2) :
    Summable fun a => ‖h a‖ := by
  have hab : Summable fun ab : A × A => ‖f ab.1‖ * ‖g ab.2‖ :=
    hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hh' : Summable (fun a : A => ∑ ab ∈ antidiagonal a, ‖f ab.1‖ * ‖g ab.2‖) :=
    summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun a : A => ‖f a‖) (g := fun a : A => ‖g a‖) hab
  refine hh'.of_nonneg_of_le (fun _ => norm_nonneg _) fun a => ?_
  rw [hh a]
  simpa only [norm_mul] using norm_sum_le (antidiagonal a) (fun ab => f ab.1 * g ab.2)

theorem ckAbsAt_mul [DecidableEq σ] {x : σ → ℝ} {f g : MvPowerSeries σ ℝ}
    (hf : ckAbsAt x f) (hg : ckAbsAt x g) :
    ckAbsAt x (f * g) :=
  ck_norm_convolution (ckTermAt x f) (ckTermAt x g) (ckTermAt x (f * g))
    hf hg (ckTermAt_mul x f g)

theorem ckEvalAt_mul [DecidableEq σ] {x : σ → ℝ} {f g : MvPowerSeries σ ℝ}
    (hf : ckAbsAt x f) (hg : ckAbsAt x g) :
    ckEvalAt x (f*g) = ckEvalAt x f * ckEvalAt x g := by
  classical
  unfold ckEvalAt
  simp_rw [ckTermAt_mul]
  exact (hf.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.of_norm
    (summable_mul_of_summable_norm hf hg)).symm

theorem ckEvalAt_eq_actual_series_sum {σ : Type*} [Fintype σ] {x : σ → ℝ}
    {f : MvPowerSeries σ ℝ} (hf : ckAbsAt x f) :
    ckEvalAt x f = (actualCoordinateMultilinearSeries f).sum x := by
  classical
  let e : (Σ n : ℕ, DegreeFibre σ n) ≃ (σ →₀ ℕ) :=
    { toFun := fun d => d.2.1
      invFun := fun d => ⟨coordinateDegree d, ⟨d, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, rfl⟩⟩ => rfl
      right_inv := fun _ => rfl }
  change (∑' d, ckTermAt x f d) =
    ∑' n, (actualCoordinateMultilinearSeries f n) (fun _ => x)
  have hdiag (n : ℕ) :
    actualCoordinateMultilinearSeries f n (fun _ => x) =
      ∑ d : DegreeFibre σ n, ckTermAt x f d.1 := by
    simpa only [ckTermAt, ckMonomialAt] using
      actual_column_multilinear_series_diagonal f n x
  have s : Summable fun d : Σ n : ℕ, DegreeFibre σ n => ckTermAt x f (e d) :=
    e.summable_iff.mpr hf.of_norm
  calc
    _ = (∑' d : Σ n : ℕ, DegreeFibre σ n, ckTermAt x f (e d)) :=
      (e.tsum_eq (ckTermAt x f)).symm
    _ = ∑' n : ℕ, ∑' d : DegreeFibre σ n, ckTermAt x f d.1 :=
      s.tsum_sigma' fun _ => (hasSum_fintype _).summable
    _ = _ := by
      apply tsum_congr
      intro n
      rw [hdiag n]
      exact tsum_fintype _

/-- Coefficientwise absolute mass; it controls substituted series even when their
actual values cancel. -/
def ckMassAt (x : σ → ℝ) (f : MvPowerSeries σ ℝ) : ℝ :=
  ∑' d, ‖ckTermAt x f d‖

theorem ckEvalAt_le_mass (x : σ → ℝ) (f : MvPowerSeries σ ℝ) (h : ckAbsAt x f) :
    ‖ckEvalAt x f‖ ≤ ckMassAt x f :=
  norm_tsum_le_tsum_norm h

private theorem ckMass_conv_le {A : Type*} [AddCommMonoid A] [HasAntidiagonal A]
    (f g h : A → ℝ) (hf : Summable fun a => ‖f a‖) (hg : Summable fun a => ‖g a‖)
    (hh : ∀ a, h a = ∑ ab ∈ antidiagonal a, f ab.1 * g ab.2) :
    (∑' a, ‖h a‖) ≤ (∑' a, ‖f a‖) * (∑' a, ‖g a‖) := by
  have hab : Summable fun ab : A × A => ‖f ab.1‖ * ‖g ab.2‖ :=
    hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  rw [hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hab]
  refine (ck_norm_convolution f g h hf hg hh).tsum_le_tsum ?_
    (summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun a : A => ‖f a‖) (g := fun a : A => ‖g a‖) hab)
  intro a
  rw [hh a]
  simpa only [norm_mul] using norm_sum_le (antidiagonal a) (fun ab => f ab.1 * g ab.2)

theorem ckMassAt_mul_le [DecidableEq σ] {x : σ → ℝ} {f g : MvPowerSeries σ ℝ}
    (hf : ckAbsAt x f) (hg : ckAbsAt x g) :
    ckMassAt x (f*g) ≤ ckMassAt x f * ckMassAt x g :=
  ckMass_conv_le (ckTermAt x f) (ckTermAt x g) (ckTermAt x (f * g)) hf hg
    (ckTermAt_mul x f g)

def ckSubstMonomial {τ : Type*} (a : σ → MvPowerSeries τ ℝ) (d : σ →₀ ℕ) :
    MvPowerSeries τ ℝ :=
  d.prod (fun i n => a i ^ n)

def ckSubstTerm {τ : Type*} (x : τ → ℝ) (a : σ → MvPowerSeries τ ℝ)
    (f : MvPowerSeries σ ℝ) (d : σ →₀ ℕ) (e : τ →₀ ℕ) : ℝ :=
  coeff d f * ckTermAt x (ckSubstMonomial a d) e

theorem ckSubstTerm_hasSum_column {τ : Type*} (x : τ → ℝ) {a : σ → MvPowerSeries τ ℝ}
    (ha : HasSubst a) (f : MvPowerSeries σ ℝ) (e : τ →₀ ℕ) :
    HasSum (fun d => ckSubstTerm x a f d e) (ckTermAt x (subst a f) e) := by
  have hfin := coeff_subst_finite ha f e
  have hcol := (summable_of_hasFiniteSupport (L := SummationFilter.unconditional (σ →₀ ℕ)) hfin).hasSum.mul_right (ckMonomialAt x e)
  rw [tsum_eq_finsum hfin] at hcol
  unfold ckTermAt
  rw [coeff_subst ha f e]
  convert hcol using 1
  ext d
  simp only [ckSubstTerm, ckTermAt, ckSubstMonomial, smul_eq_mul]
  ring

theorem ckEvalAt_subst_iterated {τ : Type*} (x : τ → ℝ) {a : σ → MvPowerSeries τ ℝ}
    (ha : HasSubst a) (f : MvPowerSeries σ ℝ)
    (hm : Summable fun de : (σ →₀ ℕ) × (τ →₀ ℕ) =>
       ‖ckSubstTerm x a f de.1 de.2‖) :
    ckEvalAt x (subst a f) = ∑' d, coeff d f * ckEvalAt x (ckSubstMonomial a d) := by
  have hs : Summable (Function.uncurry (ckSubstTerm x a f)) := hm.of_norm
  have hr (d : σ →₀ ℕ) : Summable (ckSubstTerm x a f d) := hs.prod_factor d
  have hc (e : τ →₀ ℕ) : Summable (fun d => ckSubstTerm x a f d e) :=
    (ckSubstTerm_hasSum_column x ha f e).summable
  unfold ckEvalAt
  simp_rw [← (ckSubstTerm_hasSum_column x ha f _).tsum_eq]
  rw [hs.tsum_comm' hr hc]
  apply tsum_congr
  intro d
  exact tsum_mul_left

theorem ckAbsAt_subst_of_matrix {τ : Type*} (x : τ → ℝ) {a : σ → MvPowerSeries τ ℝ}
    (ha : HasSubst a) (f : MvPowerSeries σ ℝ)
    (hm : Summable fun de : (σ →₀ ℕ) × (τ →₀ ℕ) =>
       ‖ckSubstTerm x a f de.1 de.2‖) :
    ckAbsAt x (subst a f) := by
  let v : (σ →₀ ℕ) × (τ →₀ ℕ) → ℝ := fun de => ‖ckSubstTerm x a f de.1 de.2‖
  have hsw : Summable (fun ed : (τ →₀ ℕ) × (σ →₀ ℕ) => v (ed.2,ed.1)) :=
    (Equiv.prodComm _ _).summable_iff.mpr hm
  have hmarg : Summable fun e : τ →₀ ℕ => ∑' d : σ →₀ ℕ, v (d,e) := hsw.prod
  unfold ckAbsAt
  refine hmarg.of_nonneg_of_le (fun _ => norm_nonneg _) fun e => ?_
  rw [← (ckSubstTerm_hasSum_column x ha f e).tsum_eq]
  exact norm_tsum_le_tsum_norm (hsw.prod_factor e)

theorem ckTermAt_one [DecidableEq σ] (x : σ → ℝ) (d : σ →₀ ℕ) :
    ckTermAt x (1 : MvPowerSeries σ ℝ) d = if d = 0 then 1 else 0 := by
  by_cases h : d = 0
  · subst d
    simp [ckTermAt, ckMonomialAt, coeff_one]
  · simp [ckTermAt, coeff_one, h]

theorem ckAt_one (x : σ → ℝ) :
    ckAbsAt x (1 : MvPowerSeries σ ℝ) ∧
    ckEvalAt x (1 : MvPowerSeries σ ℝ) = 1 ∧ ckMassAt x (1 : MvPowerSeries σ ℝ) = 1 := by
  classical
  have h1 : HasSum (fun d : σ →₀ ℕ => ckTermAt x (1 : MvPowerSeries σ ℝ) d) 1 := by
    simpa only [ckTermAt_one] using (hasSum_ite_eq (0 : σ →₀ ℕ) (1 : ℝ))
  have hm : HasSum (fun d : σ →₀ ℕ => ‖ckTermAt x (1 : MvPowerSeries σ ℝ) d‖) 1 := by
    convert hasSum_ite_eq (0 : σ →₀ ℕ) (1 : ℝ) using 1
    ext d
    rw [ckTermAt_one]
    split <;> simp
  exact ⟨hm.summable,h1.tsum_eq,hm.tsum_eq⟩

theorem ckAt_finset_prod {ι : Type*} (x : σ → ℝ) (s : Finset ι)
    (f : ι → MvPowerSeries σ ℝ) (h : ∀ i ∈ s, ckAbsAt x (f i)) :
    ckAbsAt x (∏ i ∈ s, f i) ∧
    ckEvalAt x (∏ i ∈ s, f i) = ∏ i ∈ s, ckEvalAt x (f i) ∧
    ckMassAt x (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ckMassAt x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨h1,h2,h3⟩ := ckAt_one x
    simpa only [prod_empty] using And.intro h1 (And.intro h2 h3.le)
  | @insert i s hi ih =>
    have hi' := h i (mem_insert_self _ _)
    obtain ⟨h1,h2,h3⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    simp only [prod_insert hi]
    refine ⟨ckAbsAt_mul hi' h1, (ckEvalAt_mul hi' h1).trans ?_, ?_⟩
    · rw [h2]
    · exact (ckMassAt_mul_le hi' h1).trans
        (mul_le_mul_of_nonneg_left h3 (tsum_nonneg fun _ => norm_nonneg _))

theorem ckAt_pow (x : σ → ℝ) (f : MvPowerSeries σ ℝ) (h : ckAbsAt x f) (n : ℕ) :
    ckAbsAt x (f^n) ∧ ckEvalAt x (f^n) = ckEvalAt x f ^ n ∧
    ckMassAt x (f^n) ≤ ckMassAt x f ^ n := by
  simpa using ckAt_finset_prod x (range n) (fun _ => f) (fun _ _ => h)

theorem ckAt_substMonomial {τ : Type*} (x : τ → ℝ)
    (a : σ → MvPowerSeries τ ℝ) (ha : ∀ i, ckAbsAt x (a i)) (d : σ →₀ ℕ) :
    ckAbsAt x (ckSubstMonomial a d) ∧
    ckEvalAt x (ckSubstMonomial a d) = ckMonomialAt (fun i => ckEvalAt x (a i)) d ∧
    ckMassAt x (ckSubstMonomial a d) ≤ ckMonomialAt (fun i => ckMassAt x (a i)) d := by
  classical
  have hp (i : σ) := ckAt_pow x (a i) (ha i) (d i)
  obtain ⟨S,E,B⟩ := ckAt_finset_prod x d.support (fun i => a i ^ d i)
    (fun i _ => (hp i).1)
  unfold ckSubstMonomial ckMonomialAt Finsupp.prod
  refine ⟨S,E.trans (Finset.prod_congr rfl fun i _ => (hp i).2.1),B.trans ?_⟩
  exact Finset.prod_le_prod₀ (fun _ _ => tsum_nonneg fun _ => norm_nonneg _)
    (fun i _ => (hp i).2.2)

theorem ckMonomialAt_nonneg {x : σ → ℝ} (hx : ∀ i, 0 ≤ x i) (d : σ →₀ ℕ) :
    0 ≤ ckMonomialAt x d :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _

theorem ckAt_subst_of_absMass {τ : Type*} (x : τ → ℝ)
    {a : σ → MvPowerSeries τ ℝ} (ha : HasSubst a) (f : MvPowerSeries σ ℝ)
    (hi : ∀ i, ckAbsAt x (a i))
    (ho : ckAbsAt (fun i => ckMassAt x (a i)) f) :
    ckAbsAt x (subst a f) ∧
    ckEvalAt x (subst a f) = ckEvalAt (fun i => ckEvalAt x (a i)) f := by
  classical
  let v : (σ →₀ ℕ) × (τ →₀ ℕ) → ℝ := fun de => ‖ckSubstTerm x a f de.1 de.2‖
  have hrow (d : σ →₀ ℕ) : Summable fun e : τ →₀ ℕ => v (d,e) := by
    simpa only [v, ckSubstTerm, norm_mul] using
      ((ckAt_substMonomial x a hi d).1 :
        Summable fun e => ‖ckTermAt x (ckSubstMonomial a d) e‖).mul_left ‖coeff d f‖
  have hv : Summable v := by
    refine (summable_prod_of_nonneg (show 0 ≤ v from fun _ => norm_nonneg _)).2 ⟨hrow,?_⟩
    unfold ckAbsAt at ho
    refine ho.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun d => ?_
    simp only [v, ckSubstTerm, norm_mul, tsum_mul_left]
    change ‖coeff d f‖ * ckMassAt x (ckSubstMonomial a d) ≤
      ‖ckTermAt (fun i => ckMassAt x (a i)) f d‖
    have hmon : 0 ≤ ckMonomialAt (fun i => ckMassAt x (a i)) d :=
      ckMonomialAt_nonneg (fun i => show 0 ≤ ckMassAt x (a i) from
        tsum_nonneg fun _ => norm_nonneg _) d
    rw [ckTermAt, norm_mul, Real.norm_of_nonneg hmon]
    exact mul_le_mul_of_nonneg_left (ckAt_substMonomial x a hi d).2.2 (norm_nonneg _)
  refine ⟨ckAbsAt_subst_of_matrix x ha f hv,(ckEvalAt_subst_iterated x ha f hv).trans ?_⟩
  unfold ckEvalAt
  apply tsum_congr
  intro d
  change coeff d f * ckEvalAt x (ckSubstMonomial a d) =
    ckTermAt (fun i => ckEvalAt x (a i)) f d
  rw [(ckAt_substMonomial x a hi d).2.1]
  rfl

theorem ckMonomialAt_norm_bound (x : σ → ℝ) (q : ℝ) (_hq : 0 ≤ q)
    (hx : ∀ i, ‖x i‖ ≤ q) (d : σ →₀ ℕ) :
    ‖ckMonomialAt x d‖ ≤ q ^ coordinateDegree d := by
  classical
  unfold ckMonomialAt Finsupp.prod
  rw [norm_prod]
  simp only [norm_pow]
  calc
    _ ≤ ∏ i ∈ d.support, q ^ d i :=
      Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) _)
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      simp [coordinateDegree, Finsupp.weight_apply, Finsupp.sum]

theorem ckTermAt_const_radius_norm (r : ℝ) (hr : 0 ≤ r) (f : MvPowerSeries σ ℝ)
    (d : σ →₀ ℕ) :
    ‖ckTermAt (fun _ => r) f d‖ = ‖coeff d f‖ * r ^ coordinateDegree d := by
  classical
  rw [ckTermAt, norm_mul, ckMonomialAt, Finsupp.prod, norm_prod]
  simp only [norm_pow, Real.norm_of_nonneg hr, Finset.prod_pow_eq_pow_sum]
  simp [coordinateDegree, Finsupp.weight_apply, Finsupp.sum]

theorem ckAbsAt_of_const_radius {x : σ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, ‖x i‖ ≤ r) {f : MvPowerSeries σ ℝ}
    (hf : ckAbsAt (fun _ => r) f) : ckAbsAt x f := by
  unfold ckAbsAt at hf ⊢
  refine hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun d => ?_
  rw [ckTermAt_const_radius_norm r hr, ckTermAt, norm_mul]
  exact mul_le_mul_of_nonneg_left (ckMonomialAt_norm_bound x r hr hx d) (norm_nonneg _)

theorem ckMassAt_le_linear_of_zero {x : σ → ℝ} {q r : ℝ} (hq : 0 ≤ q)
    (hr : 0 < r) (hqr : q ≤ r) (hx : ∀ i, ‖x i‖ ≤ q)
    {f : MvPowerSeries σ ℝ} (hz : coeff (0 : σ →₀ ℕ) f = 0)
    (hf : ckAbsAt (fun _ => r) f) :
    ckMassAt x f ≤ (q/r) * ckMassAt (fun _ => r) f := by
  have S := ckAbsAt_of_const_radius hr.le (fun i => (hx i).trans hqr) hf
  unfold ckMassAt
  rw [← tsum_mul_left]
  refine S.tsum_le_tsum (fun d => ?_) (hf.mul_left _)
  rw [ckTermAt_const_radius_norm r hr.le, ckTermAt, norm_mul]
  calc
    _ ≤ ‖coeff d f‖ * q ^ coordinateDegree d :=
      mul_le_mul_of_nonneg_left (ckMonomialAt_norm_bound x q hq hx d) (norm_nonneg _)
    _ ≤ _ := by
      have hD (hd : coordinateDegree d = 0) : d = 0 := by
        ext i
        by_contra his
        have hi : d i ≠ 0 := by simpa only [zero_apply] using his
        have hle : (1 : ℕ) ≤ coordinateDegree d :=
          Finsupp.le_weight_of_ne_zero (w := fun _ : σ => (1 : ℕ)) (fun _ => Nat.zero_le _) hi
        omega
      cases e : coordinateDegree d with
      | zero =>
        rw [hD e, hz]
        simp
      | succ n =>
        simp only [pow_succ]
        have hb : q^n ≤ r^n := pow_le_pow_left₀ hq hqr _
        calc
          ‖coeff d f‖ * (q^n * q) ≤ ‖coeff d f‖ * (r^n * q) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hq) (norm_nonneg _)
          _ = q / r * (‖coeff d f‖ * (r^n * r)) := by field_simp [ne_of_gt hr]

theorem ckAt_subst_small {τ : Type*} (x : τ → ℝ) (q r R : ℝ)
    (hq : 0 ≤ q) (hr : 0 < r) (hR : 0 ≤ R) (hqr : q ≤ r) (hx : ∀ i, ‖x i‖ ≤ q)
    {a : σ → MvPowerSeries τ ℝ} (ha : HasSubst a) (f : MvPowerSeries σ ℝ)
    (hz : ∀ i, coeff (0 : τ →₀ ℕ) (a i) = 0)
    (hi : ∀ i, ckAbsAt (fun _ => r) (a i))
    (ho : ckAbsAt (fun _ => R) f)
    (hm : ∀ i, (q/r) * ckMassAt (fun _ => r) (a i) ≤ R) :
    ckAbsAt x (subst a f) ∧
    ckEvalAt x (subst a f) = ckEvalAt (fun i => ckEvalAt x (a i)) f := by
  apply ckAt_subst_of_absMass x ha f
  · intro i
    exact ckAbsAt_of_const_radius hq hx (ckAbsAt_of_const_radius hr.le
      (fun _ => by simpa only [Real.norm_of_nonneg hq] using hqr) (hi i))
  · exact ckAbsAt_of_const_radius hR (fun i => by
      rw [Real.norm_of_nonneg (show 0 ≤ ckMassAt x (a i) from tsum_nonneg fun _ => norm_nonneg _)]
      exact (ckMassAt_le_linear_of_zero hq hr hqr hx (hz i) (hi i)).trans (hm i)) ho

theorem ckTermAt_add (x : σ → ℝ) (f g : MvPowerSeries σ ℝ) (d : σ →₀ ℕ) :
    ckTermAt x (f+g) d = ckTermAt x f d + ckTermAt x g d := by
  simp only [ckTermAt, map_add, add_mul]

theorem ckAt_add {x : σ → ℝ} {f g : MvPowerSeries σ ℝ}
    (hf : ckAbsAt x f) (hg : ckAbsAt x g) :
    ckAbsAt x (f+g) ∧ ckEvalAt x (f+g) = ckEvalAt x f + ckEvalAt x g := by
  unfold ckAbsAt ckEvalAt at *
  simp_rw [ckTermAt_add]
  exact ⟨(hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _),
    hf.of_norm.tsum_add hg.of_norm⟩

theorem ckAbsAt_const_radius_of_coefficients (r : ℝ) (hr : 0 ≤ r) (f : MvPowerSeries σ ℝ)
    (hf : Summable fun d => |coeff d f| * r ^ coordinateDegree d) :
    ckAbsAt (fun _ => r) f := by
  unfold ckAbsAt
  simp_rw [ckTermAt_const_radius_norm r hr, Real.norm_eq_abs]
  exact hf

theorem ckAt_subst_on_cube {τ : Type*} [Fintype σ] (r R : ℝ)
    (hr : 0 < r) (hR : 0 < R)
    {a : σ → MvPowerSeries τ ℝ} (ha : HasSubst a) (f : MvPowerSeries σ ℝ)
    (hz : ∀ i, coeff (0 : τ →₀ ℕ) (a i) = 0)
    (hi : ∀ i, ckAbsAt (fun _ => r) (a i)) (ho : ckAbsAt (fun _ => R) f) :
    ∃ q > 0, ∀ x : τ → ℝ, (∀ i, ‖x i‖ ≤ q) →
      ckAbsAt x (subst a f) ∧
      ckEvalAt x (subst a f) = ckEvalAt (fun i => ckEvalAt x (a i)) f := by
  classical
  let m (i : σ) := ckMassAt (fun _ => r) (a i)
  have hm0 (i : σ) : 0 ≤ m i := tsum_nonneg fun _ => norm_nonneg _
  let M : ℝ := (∑ i : σ, m i) + 1
  have hM : 0 < M := by
    have h : 0 ≤ ∑ i : σ, m i := Finset.sum_nonneg fun i _ => hm0 i
    dsimp [M]
    linarith
  have hmi (i : σ) : m i ≤ M := by
    have h : m i ≤ ∑ j : σ, m j :=
      Finset.single_le_sum (fun j _ => hm0 j) (Finset.mem_univ i)
    dsimp [M]
    linarith
  let q : ℝ := min r (r*R/M)
  have hq : 0 < q := lt_min hr (div_pos (mul_pos hr hR) hM)
  refine ⟨q,hq,fun x hx => ckAt_subst_small x q r R hq.le hr hR.le (min_le_left _ _) hx
    ha f hz hi ho fun i => ?_⟩
  change q / r * m i ≤ R
  calc
    _ ≤ q / r * M := mul_le_mul_of_nonneg_left (hmi i) (div_nonneg hq.le hr.le)
    _ ≤ ((r*R/M)/r) * M := mul_le_mul_of_nonneg_right
      ((div_le_div_iff_of_pos_right hr).2 (min_le_right _ _)) hM.le
    _ = R := by field_simp [ne_of_gt hr,ne_of_gt hM]

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.ckEvalAt_mul
#print axioms SAQG.Sections.Gravity.MaterialCK.ckAbsAt_mul
#print axioms SAQG.Sections.Gravity.MaterialCK.ckEvalAt_eq_actual_series_sum

#print axioms SAQG.Sections.Gravity.MaterialCK.ckMassAt_mul_le

#print axioms SAQG.Sections.Gravity.MaterialCK.ckEvalAt_subst_iterated
#print axioms SAQG.Sections.Gravity.MaterialCK.ckAbsAt_subst_of_matrix

#print axioms SAQG.Sections.Gravity.MaterialCK.ckAt_finset_prod
#print axioms SAQG.Sections.Gravity.MaterialCK.ckAt_pow

#print axioms SAQG.Sections.Gravity.MaterialCK.ckAt_subst_of_absMass

#print axioms SAQG.Sections.Gravity.MaterialCK.ckAbsAt_of_const_radius
#print axioms SAQG.Sections.Gravity.MaterialCK.ckMassAt_le_linear_of_zero

#print axioms SAQG.Sections.Gravity.MaterialCK.ckAt_subst_small
#print axioms SAQG.Sections.Gravity.MaterialCK.ckAt_add

#print axioms SAQG.Sections.Gravity.MaterialCK.ckAbsAt_const_radius_of_coefficients
#print axioms SAQG.Sections.Gravity.MaterialCK.ckAt_subst_on_cube
