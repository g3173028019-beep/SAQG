import Gravity.MaterialCKPositiveMass
import Mathlib.RingTheory.PowerSeries.Basic

/-! A genuine Tonelli factorization of absolute coefficient mass for
positive univariate outer power series substituted at one formal
multivariate inner series. The finitely supported formal substitution
coefficient is the starting point of the equality. -/
open Finset
open scoped BigOperators ENNReal NNReal
open MvPowerSeries
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

variable {σ : Type*} [DecidableEq σ]

omit [DecidableEq σ] in
private theorem finsuppUnitProd_pow (q : MvPowerSeries σ ℝ) (d : Unit→₀ℕ) :
    (d.prod fun _ m => q^m)=q^(d ()) := by
  have D : d = Finsupp.single () (d ()) := Finsupp.unique_single d
  calc
    _ = (Finsupp.single () (d ())).prod (fun _ m => q^m) :=
      congrArg (fun a : Unit→₀ℕ => a.prod (fun _ m => q^m)) D
    _ = _ := Finsupp.prod_single_index (pow_zero q)

theorem actual_ck_mass_positive_single_substitution
    (r : ℝ≥0) (f : PowerSeries ℝ) (q : MvPowerSeries σ ℝ)
    (F : CoeffNonnegative f) (Q : CoeffNonnegative q) (q0 : constantCoeff q=0) :
    coeffMass r (subst (fun _ : Unit => q) f) =
      ∑' n : ℕ, ENNReal.ofReal (PowerSeries.coeff n f)*coeffMass r q^n := by
  classical
  let a : Unit→MvPowerSeries σ ℝ := fun _ => q
  let H := hasSubst_of_constantCoeff_zero (a:=a) (fun _ => q0)
  let W := fun d : σ→₀ℕ => (r:ℝ≥0∞)^(coordinateDegree d)
  let K := fun (e : σ→₀ℕ) (d : Unit→₀ℕ) => coeff d f * coeff e (q^(d ()))
  have kfin (e : σ→₀ℕ) : (K e).HasFiniteSupport := by
    simpa only [a,smul_eq_mul,finsuppUnitProd_pow,K] using coeff_subst_finite H f e
  have kn (e : σ→₀ℕ) (d : Unit→₀ℕ) : 0≤K e d :=
    mul_nonneg (F _) (((coeffNonnegative_iff_self_majorization q).1 Q).pow _ |>.upper_nonnegative _)
  have Hc (e : σ→₀ℕ) : coeff e (subst a f) = ∑ᶠ d, K e d := by
    simpa only [a,smul_eq_mul,finsuppUnitProd_pow,K] using coeff_subst H f e
  have E (e : σ→₀ℕ) : ENNReal.ofReal (coeff e (subst a f))*W e =
      ∑' d : Unit→₀ℕ, ENNReal.ofReal (coeff d f)*
        (ENNReal.ofReal (coeff e (q^(d ()))) *W e) := by
    rw [Hc,finsum_eq_sum_of_support_subset (K e) (s:=(kfin e).toFinset)
        (fun _ hd => (Set.Finite.mem_toFinset _).2 hd),
      ENNReal.ofReal_sum_of_nonneg (fun d _ => kn e d),Finset.sum_mul]
    have P (d : Unit→₀ℕ) : ENNReal.ofReal (K e d)*W e =
        ENNReal.ofReal (coeff d f)*(ENNReal.ofReal (coeff e (q^(d ())))*W e) := by
      change ENNReal.ofReal (coeff d f * coeff e (q ^ d ()))*W e = _
      rw [ENNReal.ofReal_mul (F d),mul_assoc]
    simp_rw [← P]
    refine (tsum_eq_sum ?_).symm
    intro d hd
    have hz : K e d=0 := by
      by_contra hn
      exact hd ((Set.Finite.mem_toFinset _).2 hn)
    rw [hz,ENNReal.ofReal_zero,zero_mul]
  let v : (Unit→₀ℕ) ≃ ℕ := Finsupp.equivFunOnFinite.trans (Equiv.funUnique Unit ℕ)
  let G := fun (e : σ→₀ℕ) (d : Unit→₀ℕ) => ENNReal.ofReal (coeff d f)*
      (ENNReal.ofReal (coeff e (q^(d ())))*W e)
  change (∑' e, ENNReal.ofReal (coeff e (subst a f))*W e) = _
  calc
    _ = ∑' e, ∑' d, G e d := tsum_congr E
    _ = ∑' d, ∑' e, G e d := tsum_comm
    _ = ∑' d : Unit→₀ℕ, ENNReal.ofReal (coeff d f)*coeffMass r q^(d ()) := by
      apply tsum_congr
      intro d
      unfold G
      rw [ENNReal.tsum_mul_left,← coeffMass_pow r q Q]
      rfl
    _ = ∑' d : Unit→₀ℕ, ENNReal.ofReal (PowerSeries.coeff (v d) f)*coeffMass r q^(v d) := by
      apply tsum_congr
      intro d
      change _ = ENNReal.ofReal (PowerSeries.coeff (d ()) f)*coeffMass r q^(d ())
      rw [PowerSeries.coeff_def rfl]
    _ = _ := v.tsum_eq (fun n => ENNReal.ofReal (PowerSeries.coeff n f)*coeffMass r q^n)

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.actual_ck_mass_positive_single_substitution
