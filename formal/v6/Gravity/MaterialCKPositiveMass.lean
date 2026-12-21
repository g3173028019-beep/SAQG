import Gravity.MaterialCKFiniteAnalyticEvaluation
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Weighted coefficient mass on nonnegative multivariate series.
This uses genuine Tonelli identities on ENNReal, not a topological
ring evaluation at an arbitrary formal variable. It supplies a
positive absolute summability test for the actual formal upper. -/
open Finset
open scoped BigOperators ENNReal NNReal
open MvPowerSeries
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

def CoeffNonnegative {σ : Type*} (f : MvPowerSeries σ ℝ) : Prop :=
  ∀ d, 0≤coeff d f

theorem coeffNonnegative_iff_self_majorization {σ : Type*} (f : MvPowerSeries σ ℝ) :
    CoeffNonnegative f ↔ CoeffMajorized f f :=
  ⟨fun h d => (abs_of_nonneg (h d)).le, fun h => h.upper_nonnegative⟩

def coeffMass {σ : Type*} (r : ℝ≥0) (f : MvPowerSeries σ ℝ) : ℝ≥0∞ :=
  ∑' d : σ→₀ℕ, ENNReal.ofReal (coeff d f) * (r:ℝ≥0∞)^(coordinateDegree d)

theorem coordinateDegree_add {σ : Type*} (a b : σ→₀ℕ) :
    coordinateDegree (a+b)=coordinateDegree a+coordinateDegree b :=
  map_add (Finsupp.weight (fun _ : σ => (1:ℕ))) a b

theorem coeffMass_add {σ : Type*} (r : ℝ≥0) (f g : MvPowerSeries σ ℝ)
    (F : CoeffNonnegative f) (G : CoeffNonnegative g) :
    coeffMass r (f+g)=coeffMass r f + coeffMass r g := by
  unfold coeffMass
  simp_rw [map_add, ENNReal.ofReal_add (F _) (G _), add_mul, tsum_add]

private theorem ck_tsum_antidiag {D : Type*} [AddMonoid D] [DecidableEq D]
    [Finset.HasAntidiagonal D] (A B : D→ℝ≥0∞) :
    (∑' d : D, ∑ p ∈ Finset.antidiagonal d, A p.1*B p.2) =
    (∑' d : D, A d)*(∑' d : D,B d) := by
  have T (d : D) : (∑ p ∈ Finset.antidiagonal d, A p.1*B p.2) =
      ∑' p : Finset.antidiagonal d, A p.1.1*B p.1.2 := by
    exact (Finset.tsum_subtype' (Finset.antidiagonal d) (fun p : D×D => A p.1*B p.2)).symm
  let G : (Σ d : D, Finset.antidiagonal d) → ℝ≥0∞ := fun p => A p.2.1.1*B p.2.1.2
  let H : D×D → ℝ≥0∞ := fun p => A p.1*B p.2
  calc
    _ = ∑' d : D, ∑' p : Finset.antidiagonal d, A p.1.1*B p.1.2 := tsum_congr T
    _ = ∑' p, G p := (tsum_sigma' G).symm
    _ = ∑' p, H p := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq H
    _ = ∑' a : D, ∑' b : D, A a*B b := tsum_prod' (f:=H)
    _ = ∑' a : D, A a * (∑' b : D, B b) := tsum_congr (fun _ => ENNReal.tsum_mul_left)
    _ = _ := ENNReal.tsum_mul_right

theorem coeffMass_mul {σ : Type*} (r : ℝ≥0) (f g : MvPowerSeries σ ℝ)
    (F : CoeffNonnegative f) (G : CoeffNonnegative g) :
    coeffMass r (f*g)=coeffMass r f * coeffMass r g := by
  classical
  let A := fun d : σ→₀ℕ => ENNReal.ofReal (coeff d f)*(r:ℝ≥0∞)^coordinateDegree d
  let B := fun d : σ→₀ℕ => ENNReal.ofReal (coeff d g)*(r:ℝ≥0∞)^coordinateDegree d
  have E (d : σ→₀ℕ) : ENNReal.ofReal (coeff d (f*g)) * (r:ℝ≥0∞)^coordinateDegree d =
      ∑ p ∈ Finset.antidiagonal d, A p.1 * B p.2 := by
    rw [coeff_mul,ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (F _) (G _)),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [ENNReal.ofReal_mul (F _),← Finset.mem_antidiagonal.1 hp, coordinateDegree_add,pow_add]
    dsimp [A,B]
    ac_rfl
  change (∑' d : σ→₀ℕ, ENNReal.ofReal (coeff d (f*g))*(r:ℝ≥0∞)^coordinateDegree d) =
    (∑' d, A d)*(∑' d,B d)
  exact (tsum_congr E).trans (ck_tsum_antidiag (D:=σ→₀ℕ) A B)

theorem coeffMass_C {σ : Type*} [DecidableEq σ] (r : ℝ≥0) (a : ℝ) :
    coeffMass r (C a : MvPowerSeries σ ℝ) = ENNReal.ofReal a := by
  classical
  unfold coeffMass
  rw [tsum_eq_single 0]
  · simp [coordinateDegree]
  · intro d hd
    simp [coeff_C_of_ne_zero hd]

theorem coeffMass_X {σ : Type*} [DecidableEq σ] (r : ℝ≥0) (i : σ) :
    coeffMass r (X i : MvPowerSeries σ ℝ) = (r:ℝ≥0∞) := by
  classical
  unfold coeffMass
  rw [tsum_eq_single (Finsupp.single i 1)]
  · simp [coeff_X,coordinateDegree,Finsupp.weight_single]
  · intro d hd
    simp [coeff_X,hd]

theorem coeffMass_pow {σ : Type*} [DecidableEq σ] (r : ℝ≥0) (f : MvPowerSeries σ ℝ)
    (F : CoeffNonnegative f) (n : ℕ) : coeffMass r (f^n)=coeffMass r f^n := by
  induction n with
  | zero => simpa only [pow_zero,map_one,ENNReal.ofReal_one] using coeffMass_C (σ:=σ) r 1
  | succ n IH =>
      have X := ((coeffNonnegative_iff_self_majorization f).1 F).pow n
      rw [pow_succ,coeffMass_mul r _ _ X.upper_nonnegative F, IH,pow_succ]

theorem coeffNonnegative_sum {σ α : Type*} (s : Finset α) (f : α → MvPowerSeries σ ℝ)
    (F : ∀ i ∈ s, CoeffNonnegative (f i)) : CoeffNonnegative (∑ i∈s,f i) := by
  intro d
  rw [map_sum]
  exact Finset.sum_nonneg (fun i hi => F i hi d)

theorem coeffMass_sum {σ α : Type*} [DecidableEq σ] (r : ℝ≥0) (s : Finset α)
    (f : α→MvPowerSeries σ ℝ) (F : ∀ i ∈ s, CoeffNonnegative (f i)) :
    coeffMass r (∑ i∈s,f i)=∑ i∈s,coeffMass r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffMass]
  | @insert i s hi IH =>
      have H : ∀ j∈s, CoeffNonnegative (f j) := fun j hj => F j (Finset.mem_insert_of_mem hj)
      simp only [Finset.sum_insert hi]
      rw [coeffMass_add r _ _ (F i (Finset.mem_insert_self ..)) (coeffNonnegative_sum s f H), IH H]

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.coeffMass_add
#print axioms SAQG.Sections.Gravity.MaterialCK.coeffMass_mul
#print axioms SAQG.Sections.Gravity.MaterialCK.coeffMass_pow
#print axioms SAQG.Sections.Gravity.MaterialCK.coeffMass_sum
