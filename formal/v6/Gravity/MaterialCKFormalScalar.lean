import Gravity.MaterialCKFormalNormal
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! Exact formal scalar majorizing differential equation on the same
multivariate formal series ring as the coupled recurrence.
Coordinates are normalized: Z already denotes z/R, and k here is the
coefficient of U in 1-Z-kU. The positive analytic branch is supplied by
the separate bivariate leaf. This file is algebraic. -/
open scoped BigOperators ENat
open MvPowerSeries
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

variable {σ : Type*} [DecidableEq σ]

def ckGeoBase : PowerSeries ℝ := PowerSeries.mk fun _ => 1

def ckCatBase : PowerSeries ℝ :=
  PowerSeries.map (Nat.castRingHom ℝ) PowerSeries.catalanSeries

omit [DecidableEq σ] in
private theorem ckGeoBase_mul (q : MvPowerSeries σ ℝ) (q0 : constantCoeff q=0) :
    (1-q) * subst (fun _ : Unit => q) ckGeoBase = 1 := by
  have G : ckGeoBase * (1-PowerSeries.X) = (1:PowerSeries ℝ) := by
    simpa [ckGeoBase] using
      (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one (S:=ℝ) (d:=0))
  have H := hasSubst_of_constantCoeff_zero (a:=fun _ : Unit => q) fun _ => q0
  change ckGeoBase * (1-X ()) = (1:PowerSeries ℝ) at G
  have E := congrArg (substAlgHom H) G
  simp only [map_mul,map_sub,map_one,substAlgHom_X] at E
  simpa [substAlgHom_apply,mul_comm] using E

private theorem ckCatBase_equation :
    ckCatBase^2 * PowerSeries.X+1=ckCatBase := by
  have H := congrArg (PowerSeries.map (Nat.castRingHom ℝ)) PowerSeries.catalanSeries_sq_mul_X_add_one
  simpa [ckCatBase,PowerSeries.map_X] using H

omit [DecidableEq σ] in
private theorem ckCatFormal_square (q : MvPowerSeries σ ℝ) (q0 : constantCoeff q=0) :
    (subst (fun _ : Unit => q) ckCatBase)^2*q+1=subst (fun _ : Unit => q) ckCatBase := by
  have H := hasSubst_of_constantCoeff_zero (a:=fun _ : Unit => q) fun _ => q0
  have ACK : ckCatBase^2*X ()+1=ckCatBase := ckCatBase_equation
  have E := congrArg (substAlgHom H) ACK
  simp only [map_add,map_mul,map_pow,map_one,substAlgHom_X] at E
  simpa only [substAlgHom_apply] using E

def ckGeoFormal (z : MvPowerSeries σ ℝ) : MvPowerSeries σ ℝ :=
  subst (fun _ : Unit => z) ckGeoBase

def ckScalarFormal (t : σ) (z : MvPowerSeries σ ℝ) (c k : ℝ) : MvPowerSeries σ ℝ :=
  let J := ckGeoFormal z
  let Q := C (k*c) * X t * J^2
  C c * X t * J * subst (fun _ : Unit => Q) ckCatBase

theorem ck_scalar_formal_initial_slice_zero (t : σ) (z : MvPowerSeries σ ℝ) (c k : ℝ)
    (d : σ→₀ℕ) (h : d t=0) : coeff d (ckScalarFormal t z c k)=0 := by
  let J := ckGeoFormal z
  let Q := C (k*c) * X t * J^2
  let K := subst (fun _ : Unit => Q) ckCatBase
  change coeff d (C c * X t * J * K)=0
  rw [show C c * X t * J * K = X t * (C c*J*K) by ring,coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have H := congrArg (fun d : σ→₀ℕ => d t) (Finset.mem_antidiagonal.1 hp)
  rw [add_apply,h] at H
  rw [coeff_X,ite_eq_right (show p.1≠Finsupp.single t 1 by
    intro E
    rw [E,Finsupp.single_eq_same] at H
    omega),zero_mul]

omit [DecidableEq σ] in
theorem ck_scalar_formal_quadratic_identity
    (t : σ) (z : MvPowerSeries σ ℝ) (z0 : constantCoeff z=0) (c k : ℝ) :
    (1-z)*ckScalarFormal t z c k - C k*(ckScalarFormal t z c k)^2 = C c*X t := by
  let J := ckGeoFormal z
  let Q := C (k*c) * X t * J^2
  let K := subst (fun _ : Unit => Q) ckCatBase
  have JH : (1-z)*J=1 := ckGeoBase_mul z z0
  have q0 : constantCoeff Q=0 := by simp [Q]
  have KQ : K^2*Q+1=K := ckCatFormal_square Q q0
  have KK : K-K^2*Q=1 := by linear_combination -KQ
  change (1-z)*(C c*X t*J*K)-C k*(C c*X t*J*K)^2 = _
  calc
    _ = (C c*X t)*(K-K^2*Q) := by
      dsimp only [Q]
      rw [map_mul]
      linear_combination (C c*X t*K)*JH
    _ = _ := by rw [KK,mul_one]

theorem ck_scalar_formal_exact_differential_equation
    (t i : σ) (it : i≠t) (z : MvPowerSeries σ ℝ) (z0 : constantCoeff z=0)
    (zt : pderiv t z=0) (zi : pderiv i z=1) (c k : ℝ) :
    let u := ckScalarFormal t z c k
    pderiv t u = C c * ckGeoFormal (z+C k*u) * (1+C k*pderiv i u) := by
  intro u
  have u0 : constantCoeff u=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact ck_scalar_formal_initial_slice_zero t z c k 0 rfl
  let A := 1-z-C k*u
  let B := 1-z-2*C k*u
  have B0 : constantCoeff B=1 := by simp [B,z0,u0]
  have Bne : B≠0 := by intro T; simp [T] at B0
  have U : (1-z)*u-C k*u^2=C c*X t := ck_scalar_formal_quadratic_identity t z z0 c k
  have J := congrArg (pderiv t) U
  have K := congrArg (pderiv i) U
  simp only [map_sub,Derivation.leibniz,pderiv_one,pderiv_C,pderiv_X_self,
    zt,sub_zero,smul_eq_mul,pow_two] at J
  simp only [map_sub,Derivation.leibniz,pderiv_one,pderiv_C,pderiv_X_of_ne (Ne.symm it),
    zi,smul_eq_mul,pow_two] at K
  have T : B * pderiv t u = C c := by
    unfold B
    linear_combination J
  have S : B * pderiv i u = u := by
    unfold B
    linear_combination K
  have AZ : constantCoeff (z+C k*u)=0 := by simp [z0,u0]
  have G : A * ckGeoFormal (z+C k*u)=1 := by
    have E := ckGeoBase_mul (z+C k*u) AZ
    rw [sub_add_eq_sub_sub] at E
    exact E
  apply mul_left_cancel₀ Bne
  calc
    B * pderiv t u = C c := T
    _ = C c*(A * ckGeoFormal (z+C k*u)) := by rw [G,mul_one]
    _ = B*(C c*ckGeoFormal (z+C k*u)*(1+C k*pderiv i u)) := by
      dsimp only [A,B] at *
      linear_combination -C c*ckGeoFormal (z+C k*u)*C k*S

theorem ck_scalar_formal_coefficients_nonnegative
    (t : σ) (z : MvPowerSeries σ ℝ) (z0 : constantCoeff z=0)
    (zp : ∀ d, 0≤coeff d z) (c k : ℝ) (hc : 0≤c) (hk : 0≤k) :
    ∀ d, 0≤coeff d (ckScalarFormal t z c k) := by
  have cz (b : ℝ) (hb : 0≤b) :
      CoeffMajorized (C b : MvPowerSeries σ ℝ) (C b) := by
    intro d
    rw [abs_of_nonneg (by rw [coeff_C]; split_ifs <;> positivity : 0≤coeff d (C b : MvPowerSeries σ ℝ))]
  have XT : CoeffMajorized (X t : MvPowerSeries σ ℝ) (X t) := by
    intro d
    rw [coeff_X,abs_of_nonneg (by split_ifs <;> positivity)]
  have ZZ : CoeffMajorized z z := fun d => (abs_of_nonneg (zp d)).le
  have GG : CoeffMajorized ckGeoBase ckGeoBase := by
    intro e
    rw [← PowerSeries.coeff_def (s:=e) (n:=e ()) rfl]
    simp [ckGeoBase]
  have KK : CoeffMajorized ckCatBase ckCatBase := by
    intro e
    rw [← PowerSeries.coeff_def (s:=e) (n:=e ()) rfl]
    simp [ckCatBase]
  let J := ckGeoFormal z
  let Q := C (k*c) * X t * J^2
  have Jp : CoeffMajorized J J := GG.subst (fun _ : Unit => ZZ) (fun _ => z0) (fun _ => z0)
  have Qp : CoeffMajorized Q Q := ((cz (k*c) (mul_nonneg hk hc)).mul XT).mul (Jp.pow 2)
  have q0 : constantCoeff Q=0 := by simp [Q]
  have Kp := KK.subst (fun _ : Unit => Qp) (fun _ => q0) (fun _ => q0)
  exact ((((cz c hc).mul XT).mul Jp).mul Kp).upper_nonnegative

omit [DecidableEq σ] in
theorem ck_geo_subst_exact
    {τ : Type*} (a : τ→MvPowerSeries σ ℝ) (a0 : ∀ j, constantCoeff (a j)=0)
    [Finite τ] (z : MvPowerSeries τ ℝ) (z0 : constantCoeff z=0) :
    subst a (ckGeoFormal z)=ckGeoFormal (subst a z) := by
  unfold ckGeoFormal
  exact subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero (a:=fun _ : Unit => z) (fun _ => z0))
    (hasSubst_of_constantCoeff_zero a0) ckGeoBase

theorem normal_primitive_of_derivative_zero_face
    (t : σ) (f : MvPowerSeries σ ℝ) (Z : ∀ d, d t=0 → coeff d f=0) :
    timePrimitive t (pderiv t f)=f := by
  ext d
  rw [timePrimitive_coeff]
  split_ifs with h
  · exact (Z d h).symm
  · rw [coeff_pderiv,Finsupp.sub_add_single_one_cancel h,
      Finsupp.tsub_apply,Finsupp.single_eq_same]
    have D : ((d t-1:ℕ):ℝ)+1=(d t:ℝ) := by exact_mod_cast (Nat.sub_add_cancel (by omega : 1≤d t))
    rw [D,mul_div_cancel_right₀ _ (by exact_mod_cast h)]


end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.ck_scalar_formal_initial_slice_zero
#print axioms SAQG.Sections.Gravity.MaterialCK.ck_scalar_formal_quadratic_identity
#print axioms SAQG.Sections.Gravity.MaterialCK.ck_scalar_formal_exact_differential_equation

#print axioms SAQG.Sections.Gravity.MaterialCK.ck_scalar_formal_coefficients_nonnegative
#print axioms SAQG.Sections.Gravity.MaterialCK.normal_primitive_of_derivative_zero_face
#print axioms SAQG.Sections.Gravity.MaterialCK.ck_geo_subst_exact
