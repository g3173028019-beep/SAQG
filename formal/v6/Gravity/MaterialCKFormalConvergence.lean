import Gravity.MaterialCKMassSubstitution
import Gravity.MaterialCKCoupledUpper
import Gravity.MaterialCKCatalanMajorant

/-! Absolute convergence of the *same formal Catalan upper* which
bounds every coupled formal coefficient. The proof uses its
nonnegative weighted mass, not a separately supplied convergent
upper. Consequently the actual coupled formal coefficients have an
analytic evaluation on a positive common ball when their inputs
are bounded by the exact normalized common upper. The proof does not
yet assert equivalence with the real PDE under evaluation. -/
open Finset
open scoped BigOperators ENNReal NNReal
open MvPowerSeries
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

variable {σ κ : Type*} [DecidableEq σ]

private theorem ck_mass_geo_half (r : ℝ≥0) (z : MvPowerSeries σ ℝ)
    (Z : CoeffNonnegative z) (Z0 : constantCoeff z=0)
    (half : coeffMass r z≤ENNReal.ofReal (1/2)) :
    coeffMass r (ckGeoFormal z) ≤ ENNReal.ofReal 2 := by
  have H : CoeffNonnegative ckGeoBase := fun d => by
    rw [← PowerSeries.coeff_def (s:=d) (n:=d ()) rfl]
    simp [ckGeoBase]
  rw [ckGeoFormal,actual_ck_mass_positive_single_substitution r ckGeoBase z H Z Z0]
  simp only [ckGeoBase,PowerSeries.coeff_mk,ENNReal.ofReal_one,one_mul]
  refine (tsum_le_tsum (fun n => pow_le_pow_left half n)).trans_eq ?_
  have s := summable_geometric_of_lt_one (r:=1/2) (by norm_num) (by norm_num)
  simp_rw [← ENNReal.ofReal_pow (by norm_num : 0≤(1/2:ℝ))]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) s,
    tsum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)]
  norm_num

private theorem ck_mass_catalan_eighth (r : ℝ≥0) (q : MvPowerSeries σ ℝ)
    (Q : CoeffNonnegative q) (Q0 : constantCoeff q=0)
    (h : coeffMass r q ≤ ENNReal.ofReal (1/8)) :
    coeffMass r (subst (fun _ : Unit => q) ckCatBase) < ∞ := by
  have H : CoeffNonnegative ckCatBase := fun d => by
    rw [← PowerSeries.coeff_def (s:=d) (n:=d ()) rfl]
    simp [ckCatBase]
  rw [actual_ck_mass_positive_single_substitution r ckCatBase q H Q Q0]
  have S := (summed_catalan_absolute (1/8) (by norm_num)).of_norm
  have P (n : ℕ) : PowerSeries.coeff n ckCatBase = (catalan n:ℝ) := by
    rw [ckCatBase,PowerSeries.coeff_map,PowerSeries.catalanSeries_coeff]
    rfl
  have B (n : ℕ) : ENNReal.ofReal (PowerSeries.coeff n ckCatBase)*coeffMass r q^n ≤
      ENNReal.ofReal (catalanTerms (1/8) n) := by
    rw [P, catalanTerms, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num : 0≤(1/8:ℝ))]
    gcongr
  exact (tsum_le_tsum B).trans_lt S.tsum_ofReal_lt_top


private theorem ck_formal_mass_finite_on_small_ball
    (r : ℝ≥0) (t : σ) (z : MvPowerSeries σ ℝ) (Z : CoeffNonnegative z)
    (Z0 : constantCoeff z=0) (c k : ℝ) (hc : 0≤c) (hk : 0≤k)
    (hz : coeffMass r z≤ENNReal.ofReal (1/2)) (hSmall : 4*(k*c)*(r:ℝ)≤1/8) :
    coeffMass r (ckScalarFormal t z c k)<∞ := by
  let J := ckGeoFormal z
  let Q := C (k*c) * X t * J^2
  let K := subst (fun _ : Unit => Q) ckCatBase
  have Jm := ck_mass_geo_half r z Z Z0 hz
  have Cpos (a : ℝ) (p : 0≤a) : CoeffMajorized (C a : MvPowerSeries σ ℝ) (C a) :=
    (coeffNonnegative_iff_self_majorization _).1 (fun d => by rw [coeff_C]; split_ifs <;> positivity)
  have Xt : CoeffMajorized (X t : MvPowerSeries σ ℝ) (X t) :=
    (coeffNonnegative_iff_self_majorization _).1 (fun d => by rw [coeff_X]; split_ifs <;> positivity)
  have Jp : CoeffMajorized J J := by
    apply CoeffMajorized.subst _ (fun _ : Unit => (coeffNonnegative_iff_self_majorization z).1 Z)
      (fun _ => Z0) (fun _ => Z0)
    apply (coeffNonnegative_iff_self_majorization _).1
    intro d
    simp [ckGeoBase,← PowerSeries.coeff_def (s:=d) (n:=d ()) rfl]
  have Qp : CoeffMajorized Q Q := ((Cpos (k*c) (mul_nonneg hk hc)).mul Xt).mul (Jp.pow 2)
  have Qm : coeffMass r Q≤ENNReal.ofReal (1/8) := by
    change coeffMass r (C (k*c)*X t*J^2)≤_
    rw [coeffMass_mul r _ _ ((Cpos (k*c) (mul_nonneg hk hc)).mul Xt).upper_nonnegative
      (Jp.pow 2).upper_nonnegative,
      coeffMass_mul r _ _ (Cpos (k*c) (mul_nonneg hk hc)).upper_nonnegative Xt.upper_nonnegative,
      coeffMass_C, coeffMass_X,coeffMass_pow r _ Jp.upper_nonnegative]
    calc
      _ ≤ ENNReal.ofReal (k*c)*(r:ℝ≥0∞)*(ENNReal.ofReal 2)^2 :=
        by gcongr
      _ = ENNReal.ofReal (4*(k*c)*(r:ℝ)) := by
        rw [← ENNReal.ofReal_pow (by norm_num : 0≤(2:ℝ)),← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (mul_nonneg hk hc),← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal hSmall
  have Q0 : constantCoeff Q=0 := by simp [Q]
  have KM : coeffMass r K<∞ := ck_mass_catalan_eighth r Q Qp.upper_nonnegative Q0 Qm
  have Kp : CoeffMajorized K K := by
    apply CoeffMajorized.subst _ (fun _ : Unit => Qp) (fun _ => Q0) (fun _ => Q0)
    apply (coeffNonnegative_iff_self_majorization _).1
    intro d
    simp [ckCatBase,← PowerSeries.coeff_def (s:=d) (n:=d ()) rfl]
  change coeffMass r (C c * X t * J * K)<∞
  rw [coeffMass_mul r _ _ (((Cpos c hc).mul Xt).mul Jp).upper_nonnegative Kp.upper_nonnegative,
    coeffMass_mul r _ _ ((Cpos c hc).mul Xt).upper_nonnegative Jp.upper_nonnegative,
    coeffMass_mul r _ _ (Cpos c hc).upper_nonnegative Xt.upper_nonnegative,coeffMass_C, coeffMass_X]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
    (Jm.trans_lt ENNReal.ofReal_lt_top)) KM

variable [Fintype σ] [Fintype κ]

theorem actual_ck_formal_upper_has_finite_mass
    (t : σ) (c : ℝ) (hc : 0≤c) :
    ∃ r : ℝ≥0, 0<r ∧ coeffMass r
      (ckScalarFormal t (ckTangentialSum t) c (ckRowCount t κ))<∞ := by
  let d : ℝ := ((Finset.univ : Finset σ).erase t).card
  let k := ckRowCount t κ
  have k0 : 0≤k := by unfold k ckRowCount; positivity
  have d0 : 0≤d := by unfold d; positivity
  let R : ℝ := 32*(d+k*c+1)
  have R0 : 0<R := by unfold R; positivity
  let r : ℝ≥0 := ⟨1/R,(one_div_pos.2 R0).le⟩
  have small_d : d*(r:ℝ)≤1/2 := by
    change d*(1/R)≤1/2
    rw [mul_one_div,div_le_iff₀ R0]
    unfold R
    linarith [mul_nonneg k0 hc]
  have small_k : 4*(k*c)*(r:ℝ)≤1/8 := by
    change 4*(k*c)*(1/R)≤1/8
    rw [mul_one_div,div_le_iff₀ R0]
    unfold R
    linarith
  let z := ckTangentialSum t
  have z0 : constantCoeff z=0 := by simp [z,ckTangentialSum]
  have Zx (i : σ) : CoeffNonnegative (X i : MvPowerSeries σ ℝ) := fun d => by
    rw [coeff_X]
    split_ifs <;> positivity
  have Z : CoeffNonnegative z := coeffNonnegative_sum _ _ (fun i _ => Zx i)
  have hz : coeffMass r z ≤ ENNReal.ofReal (1/2) := by
    unfold z ckTangentialSum
    rw [coeffMass_sum r _ _ (fun i _ => Zx i)]
    simp_rw [coeffMass_X]
    rw [Finset.sum_const,nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast]
    change ENNReal.ofReal d*(r:ℝ≥0∞)≤_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul d0]
    exact ENNReal.ofReal_le_ofReal small_d
  exact ⟨r,one_div_pos.2 R0,ck_formal_mass_finite_on_small_ball r t z Z z0 c k hc k0 hz small_k⟩

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.actual_ck_formal_upper_has_finite_mass
