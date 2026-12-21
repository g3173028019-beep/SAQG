import Gravity.Section27ActualAnnularBranch
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Isothermal rather than topological lifting of the actual §27 cap.
The torus distance squared s uses R(ρ)=c*s. This module proves the
smooth inverse, the pushed-back conformal area weight (exactly one in
the matching flat collar), and the radial area-doubling integral. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1300000

private theorem iso_radial_small_derivative (r : ℝ) (H : r<1) :
    HasDerivAt isothermalRadius 1 r := by
  apply (hasDerivAt_id r).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds H] with s S
  exact isothermalRadius_at_centre s (show s<1 from S).le

theorem actual_isothermal_radius_positive_derivative (r : ℝ) :
    0<deriv isothermalRadius r := by
  by_cases H : 0<r
  · rw [(actual_cap_isothermal_radius_ode r H).deriv]
    exact div_pos (isothermalRadius_pos r H) (capRadiusProfile_pos r H)
  · rw [(iso_radial_small_derivative r (lt_of_le_of_lt (not_lt.mp H) zero_lt_one)).deriv]
    norm_num

theorem actual_isothermal_radius_surjective : Function.Surjective isothermalRadius := by
  intro y
  let lo := min 0 y
  let hi := 3+|y|/isoWeldScale
  have C := isoWeldScale_pos
  have hi0 : 3≤hi := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) C.le)
  have lo0 : lo≤0 := min_le_left _ _
  have L : isothermalRadius lo≤y := by
    rw [isothermalRadius_at_centre lo (lo0.trans (by norm_num))]
    exact min_le_right _ _
  have H : y ≤ isothermalRadius hi := by
    rw [actual_cap_isothermal_radius_weld_collar hi hi0,
      concreteWeldRadius_collar hi (by linarith)]
    let J := concreteWeldIntercept
    have J0 : 0≤J := concreteWeldIntercept_bounds.1
    have U : |y|/isoWeldScale≤hi+J := by unfold hi; linarith
    have V : 0 ≤ hi+J := by linarith
    have W : 0 ≤ hi+J-1 := by linarith
    have P : hi+J ≤ (hi+J)^2 := by nlinarith only [mul_nonneg V W]
    have Q := mul_le_mul_of_nonneg_left (U.trans P) C.le
    rw [mul_div_cancel₀ _ C.ne'] at Q
    exact (le_abs_self y).trans Q
  have R := intermediate_value_Icc (show lo≤hi by linarith) isothermalRadius_smooth.continuous.continuousOn ⟨L,H⟩
  obtain ⟨x,_,E⟩ := R
  exact ⟨x,E⟩

def isothermalRadiusEquiv : ℝ ≃ ℝ :=
  Equiv.ofBijective isothermalRadius
    ⟨actual_cap_isothermal_radius_increasing.injective,actual_isothermal_radius_surjective⟩

def actualPillowRadius (s : ℝ) : ℝ := isothermalRadiusEquiv.symm (isoWeldScale*s)

theorem actual_pillow_radius_readback (s : ℝ) :
    isothermalRadius (actualPillowRadius s)=isoWeldScale*s :=
  isothermalRadiusEquiv.apply_symm_apply _

theorem actual_pillow_radius_at_iso (r : ℝ) :
    actualPillowRadius (isothermalRadius r/isoWeldScale)=r := by
  apply actual_cap_isothermal_radius_increasing.injective
  rw [actual_pillow_radius_readback,mul_div_cancel₀ _ isoWeldScale_pos.ne']

private theorem isothermalRadiusEquiv_symm_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (isothermalRadiusEquiv.symm : ℝ→ℝ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  let r := isothermalRadiusEquiv.symm w
  have E : isothermalRadius r=w := isothermalRadiusEquiv.apply_symm_apply _
  have F := isothermalRadius_smooth.contDiffAt (x:=r)
  have D := ((isothermalRadius_smooth.differentiable (by simp)) r).hasDerivAt
  have N := (actual_isothermal_radius_positive_derivative r).ne'
  have J := D.hasFDerivAt_equiv N
  have R := F.to_localInverse J (by simp)
  rw [E] at R
  apply R.congr_of_eventuallyEq
  have V := (F.hasStrictFDerivAt J (by simp)).eventually_right_inverse
  rw [E] at V
  filter_upwards [V] with t T
  apply actual_cap_isothermal_radius_increasing.injective
  exact (isothermalRadiusEquiv.apply_symm_apply t).trans T.symm

theorem actual_pillow_radius_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) actualPillowRadius :=
  isothermalRadiusEquiv_symm_smooth.comp (contDiff_const.mul contDiff_id)

theorem actual_pillow_radius_pos (s : ℝ) (H : 0<s) : 0<actualPillowRadius s := by
  apply actual_cap_isothermal_radius_increasing.lt_iff_lt.mp
  rw [isothermalRadius_at_centre 0 (by norm_num),actual_pillow_radius_readback]
  exact mul_pos isoWeldScale_pos H

private theorem cap_conformal_weight_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) capConformalWeight := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases R : 0<r
  · apply (capRadiusProfile_smooth.contDiffAt.div isothermalRadius_smooth.contDiffAt
      (isothermalRadius_pos r R).ne').congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds R] with s S
    exact ite_eq_right (not_le_of_gt S)
  · apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt (not_lt.mp R) zero_lt_one)] with s S
    exact actual_isothermal_cap_centre_unit_weight s (show s<1 from S).le

/-- Squared torus distance is s, and the physical argument of the
cap metric is the genuine isothermal inverse. -/
def actualPillowCapWeightSq (s : ℝ) : ℝ :=
  4*isoWeldScale^2*s*(capConformalWeight (actualPillowRadius s))^2

def actualPillowOldDistSq (s : ℝ) : ℝ := (concreteWeldRadius (actualPillowRadius s))^2

theorem actual_pillow_cap_weight_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) actualPillowCapWeightSq :=
  (contDiff_const.mul contDiff_id).mul ((cap_conformal_weight_smooth.comp actual_pillow_radius_smooth).pow 2)

theorem actual_pillow_old_dist_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) actualPillowOldDistSq :=
  (concreteWeldRadius_smooth.comp actual_pillow_radius_smooth).pow 2

theorem actual_pillow_cap_weight_nonnegative (s : ℝ) (S : 0≤s) :
    0≤actualPillowCapWeightSq s := by unfold actualPillowCapWeightSq; positivity

/-- Both the density and the old squared distance exactly match
the two unmodified flat-sheet collars beyond the true inner radius. -/
theorem actual_pillow_cap_weight_and_label_match_flat (s : ℝ)
    (S : (concreteWeldRadius 3)^2≤s) :
    actualPillowCapWeightSq s=1 ∧ actualPillowOldDistSq s=s := by
  let r := actualPillowRadius s
  have C := isoWeldScale_pos
  have R : 3≤r := by
    apply actual_cap_isothermal_radius_increasing.le_iff_le.mp
    rw [actual_cap_isothermal_radius_weld_collar 3 le_rfl,actual_pillow_radius_readback]
    exact mul_le_mul_of_nonneg_left S C.le
  have R0 : 0<r := (by norm_num : 0<(3:ℝ)).trans_le R
  have T := actual_cap_isothermal_radius_weld_collar r R
  have E : (concreteWeldRadius r)^2=s := by
    apply mul_left_cancel₀ C.ne'
    exact T.symm.trans (actual_pillow_radius_readback s)
  have A : 0<concreteWeldRadius r := by
    rw [concreteWeldRadius_collar r (by linarith)]
    linarith [concreteWeldIntercept_bounds.1]
  have Q : capRadiusProfile r=concreteWeldRadius r/2 := by
    unfold capRadiusProfile
    rw [concreteWeldRadius_metric_collar r R]
  refine ⟨?_,E⟩
  unfold actualPillowCapWeightSq
  change 4*isoWeldScale^2*s*(capConformalWeight r)^2=1
  rw [capConformalWeight,ite_eq_right (not_le_of_gt R0),Q,T,←E]
  field_simp [C.ne',A.ne']
  ring

/-- Radial area conversion on each actual cap. With angular
integration π in the squared torus radius and 2π in the cap radial
coordinate, the exact area factor is two; no cone-centre limit is
used in this one-dimensional substitution. -/
theorem actual_pillow_cap_radial_area_doubling (f : ℝ→ℝ) (F : Continuous f)
    (b : ℝ) (B : 0≤b) :
    (∫ s in (0:ℝ)..(isothermalRadius b/isoWeldScale),
      actualPillowCapWeightSq s*f (actualPillowRadius s)) =
      4*(∫ r in (0:ℝ)..b, capRadiusProfile r*f r) := by
  let g := fun s=>actualPillowCapWeightSq s*f (actualPillowRadius s)
  let q := fun r=>isothermalRadius r/isoWeldScale
  let q' := fun r=>deriv isothermalRadius r/isoWeldScale
  have CG : Continuous g :=
    actual_pillow_cap_weight_smooth.continuous.mul (F.comp actual_pillow_radius_smooth.continuous)
  have CQ : Continuous q' := (isothermalRadius_smooth.continuous_deriv (by simp)).div_const _
  have D (r : ℝ) (_ : r∈uIcc (0:ℝ) b) : HasDerivAt q (q' r) r :=
    ((isothermalRadius_smooth.differentiable (by simp) r).hasDerivAt).div_const _
  have E := intervalIntegral.integral_comp_mul_deriv D CQ.continuousOn CG
  have q0 : q 0=0 := by unfold q; rw [isothermalRadius_at_centre 0 (by norm_num),zero_div]
  rw [q0] at E
  change (∫ s in (0:ℝ)..q b,g s)=_
  rw [←E,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r H
  rw [uIcc_of_le B] at H
  have R : actualPillowRadius (q r)=r := actual_pillow_radius_at_iso r
  change (4*isoWeldScale^2*q r*(capConformalWeight (actualPillowRadius (q r)))^2 *
    f (actualPillowRadius (q r)))*q' r=4*(capRadiusProfile r*f r)
  rw [R]
  rcases H.1.eq_or_lt with h|h
  · subst r
    rw [q0]
    have S : capRadiusProfile 0=0 := by simp [capRadiusProfile,coreRadius]
    rw [S]
    ring
  · have R0 : 0 < isothermalRadius r := isothermalRadius_pos r h
    have S0 : 0<capRadiusProfile r := capRadiusProfile_pos r h
    rw [capConformalWeight,ite_eq_right (not_le_of_gt h)]
    unfold q q'
    rw [(actual_cap_isothermal_radius_ode r h).deriv]
    field_simp [isoWeldScale_pos.ne',R0.ne',S0.ne']

#print axioms actual_isothermal_radius_surjective
#print axioms actual_pillow_radius_smooth
#print axioms actual_pillow_radius_at_iso
#print axioms actual_pillow_cap_weight_smooth
#print axioms actual_pillow_old_dist_smooth
#print axioms actual_pillow_cap_weight_and_label_match_flat
#print axioms actual_pillow_cap_radial_area_doubling
end
end SAQG.Full.Gravity.ProductScreen
