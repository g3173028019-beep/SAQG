import Foundation.Microgeometry
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# Occupied guide calibration, bounded-rate clock and common charge
Long manuscript section cg:section. This file does not identify first
moments with a new guide at each cell. A different pickup is not the
uniform cylinder mounting. The rotor rest work is counted explicitly.
-/

open scoped BigOperators
namespace SAQG.Quantum

section Clock

noncomputable def railCost (I nu D : ℝ) : ℝ :=
  I*nu^2*(Real.sqrt (1+D^2/(I^2*nu^2))-1)

noncomputable def railRate (I nu D : ℝ) : ℝ :=
  D/(I*Real.sqrt (1+D^2/(I^2*nu^2)))

theorem railCost_nonnegative (I nu D : ℝ) (hI : 0 < I) :
    0 ≤ railCost I nu D := by
  unfold railCost
  apply mul_nonneg (by positivity)
  have h : 1 ≤ Real.sqrt (1 + D^2/(I^2*nu^2)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    simpa only [Real.sqrt_one] using
      (Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+D^2/(I^2*nu^2) by linarith only [show 0 ≤ D^2/(I^2*nu^2) by positivity]))
  linarith

theorem railCost_zero (I nu : ℝ) : railCost I nu 0 = 0 := by simp [railCost]

theorem railCost_identity (I nu D : ℝ) (hI : 0 < I) (hn : 0 < nu) :
    D^2 = 2*I*railCost I nu D + (railCost I nu D)^2/nu^2 := by
  have h : (Real.sqrt (1 + D^2/(I^2*nu^2)))^2 = 1 + D^2/(I^2*nu^2) :=
    Real.sq_sqrt (by positivity)
  unfold railCost
  calc
    D^2 = I^2*nu^2 * ((Real.sqrt (1 + D^2/(I^2*nu^2)))^2 - 1) := by
      rw [h]; field_simp <;> ring
    _ = _ := by field_simp <;> ring

theorem railCost_upper (I nu D : ℝ) (hI : 0 < I) (hn : 0 < nu) :
    railCost I nu D ≤ D^2/(2*I) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*I)).2
  nlinarith only [railCost_identity I nu D hI hn,
    (show 0 ≤ (railCost I nu D)^2/nu^2 by positivity)]

theorem railCost_abs_residual (I nu D : ℝ) (hI : 0 < I) (hn : 0 < nu) :
    |D| ≤ Real.sqrt (2*I*railCost I nu D) + railCost I nu D/nu := by
  have hc := railCost_nonnegative I nu D hI
  have h1 : 0 ≤ Real.sqrt (2*I*railCost I nu D) := Real.sqrt_nonneg _
  have h2 : 0 ≤ railCost I nu D/nu := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ 2*I*railCost I nu D by positivity)
  have hx := railCost_identity I nu D hI hn
  have hh : (railCost I nu D/nu)^2 = (railCost I nu D)^2/nu^2 := by rw [div_pow]
  nlinarith only [sq_abs D, abs_nonneg D, mul_nonneg h1 h2, add_nonneg h1 h2, hs, hx, hh]

/-- An accelerated non-rotating registered strip has positive lapse for
all its radii when the rail rate is below the reciprocal maximum radius. -/
theorem strip_lapse_positive (rho R nu v : ℝ)
    (hr : 0 ≤ rho) (hR : rho ≤ R) (hn : 0 < nu) (hv : |v| < nu)
    (hcap : R*nu < 1) : 0 < 1-rho*v := by
  have h1 : rho*v ≤ rho*nu := mul_le_mul_of_nonneg_left
    ((le_abs_self v).trans hv.le) hr
  have h2 : rho*nu ≤ R*nu := mul_le_mul_of_nonneg_right hR hn.le
  linarith

/-- On a uniformly mounted cylinder, the rest energy of the occupied
population is sampled by one lever; the circumference is not an extra load. -/
theorem uniform_calibration (M rho ell E pi : ℝ)
    (hr : rho ≠ 0) (hl : ell ≠ 0) (hp : pi ≠ 0) :
    (rho*M*E)/(2*(2*pi*rho*ell)) = M/(4*pi)*(E/ell) := by
  field_simp
  <;> ring

theorem matched_sector_ground (M E rest rho I nu P K G : ℝ)
    (hI : 0 < I) (hg : M*E ≤ G)
    (hp : P = rho*M*E) (hk : K = rho*G) :
    M*E+rest ≤ G+rest+railCost I nu (P-K) ∧
    (G = M*E → G+rest+railCost I nu (P-K) = M*E+rest) := by
  refine ⟨by linarith [railCost_nonnegative I nu (P-K) hI], ?_⟩
  intro h
  subst G
  rw [hp,hk,mul_assoc,sub_self,railCost_zero,add_zero]

theorem finite_rail_expectation_upper {ι : Type*} [Fintype ι]
    (weight deviation : ι → ℝ) (I nu : ℝ)
    (hI : 0 < I) (hn : 0 < nu) (hw : ∀ i, 0 ≤ weight i) :
    (∑ i, weight i*railCost I nu (deviation i)) ≤
      (∑ i, weight i*(deviation i)^2)/(2*I) := by
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (railCost_upper I nu (deviation i) hI hn) (hw i)

theorem low_work_charge_bound (P M k K sigma eps gap cK I nu absD : ℝ)
    (guideBound : |K-M*k| ≤ 2*sigma*Real.sqrt (M*eps/gap)+cK*eps)
    (spreadBound : absD ≤ Real.sqrt (2*I*eps)+eps/nu)
    (meanBound : |P-K| ≤ absD) :
    |P-M*k| ≤ 2*sigma*Real.sqrt (M*eps/gap)+Real.sqrt (2*I*eps)+(cK+1/nu)*eps := by
  have h : P-M*k = (P-K)+(K-M*k) := by ring
  rw [h]
  calc
    |(P-K)+(K-M*k)| ≤ |P-K|+|K-M*k| := abs_add_le _ _
    _ ≤ _ := by
      have he := meanBound.trans spreadBound
      rw [add_mul, one_div_mul_eq_div]
      linarith

end Clock

section ChargeGraph
variable {ι : Type*} [Fintype ι]

theorem dress_canonical_form (A beta P pi dA dBeta : ℝ) (hA : A ≠ 0) :
    P*dBeta + pi*dA = (P/A)*(A*dBeta+beta*dA)+(pi-(P/A)*beta)*dA := by
  field_simp
  <;> ring

theorem connected_charge (edge : ι → ι → Prop) (p : ι → ℝ)
    (link : ∀ i j, edge i j → p i = p j)
    (connected : ∀ i j, Relation.ReflTransGen edge i j) (i j : ι) :
    p i = p j := by
  induction connected i j with
  | refl => rfl
  | tail _ e ih => exact ih.trans (link _ _ e)

theorem connected_canonical_pair (edge : ι → ι → Prop) (p q : ι → ℝ)
    (link : ∀ i j, edge i j → p i = p j)
    (connected : ∀ i j, Relation.ReflTransGen edge i j) (root : ι) :
    (∑ i, p i*q i) = p root * ∑ i, q i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [connected_charge edge p link connected i root])

theorem integrated_relative_phase (P a b : ℝ) :
    P*a + (-P)*b = P*(a-b) := by ring

theorem cannot_shift_only_one_specific_charge
    (edge : ι → ι → Prop) (p before : ι → ℝ)
    (link : ∀ i j, edge i j → p i = p j)
    (prior : ∀ i j, before i = before j)
    (connected : ∀ i j, Relation.ReflTransGen edge i j)
    (unaffected affected : ι) (h : p unaffected = before unaffected) :
    p affected = before affected :=
  (connected_charge edge p link connected affected unaffected).trans
    (h.trans (prior unaffected affected))

/-- Independent lever tests apply to each fresh meter. Dividing by the
corresponding physical cell volume does not reward opposite orientations. -/
theorem independent_reference_cost (p A R ell E : ℝ) (hA : 0 < A)
    (hR : 0 < R) (hl : 0 < ell) (h : p*A ≤ R*E) :
    p/(R*ell) ≤ E/(A*ell) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_right h hl.le]

end ChargeGraph

theorem lorentz_mixed_bracket {R : Type*} [Ring R]
    (J1 J2 K1 K2 D d i : R)
    (hD : D = d*(K1-K2))
    (hd1 : Commute J1 d) (hd2 : Commute J2 d) (hdi : Commute d i)
    (a : J1*K1-K1*J1 = i*K1) (b : J2*K2-K2*J2 = i*K2)
    (off1 : Commute J1 K2) (off2 : Commute J2 K1) :
    (J1+J2)*D-D*(J1+J2) = i*D := by
  subst D
  have h1 : J1*(d*(K1-K2)) = d*(J1*K1-J1*K2) := by
    rw [← mul_assoc, hd1.eq, mul_assoc, mul_sub]
  have h2 : J2*(d*(K1-K2)) = d*(J2*K1-J2*K2) := by
    rw [← mul_assoc, hd2.eq, mul_assoc, mul_sub]
  rw [add_mul, h1, h2, mul_assoc, ← mul_add, ← mul_sub, ← mul_assoc i d, ← hdi.eq, mul_assoc]
  congr 1
  calc
    (J1*K1-J1*K2)+(J2*K1-J2*K2)-(K1-K2)*(J1+J2) =
      (J1*K1-K1*J1)-(J2*K2-K2*J2) + (J2*K1-K1*J2) - (J1*K2-K2*J1) := by noncomm_ring
    _ = i*(K1-K2) := by rw [a,b,off1.eq,off2.eq,sub_self,sub_self,add_zero,sub_zero,mul_sub]

end SAQG.Quantum
