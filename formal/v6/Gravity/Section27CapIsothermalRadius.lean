import Gravity.Section27CapCollar
import Gravity.Section27CapMetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Genuine isothermal radius of the original resolved M=2 unit cap,
SAQG long manuscript 7512–7527. The logarithmic correction is exactly
zero on the flat core centre; the resulting radius is a constant
multiple of the actual quadratic Cartesian weld radius in the collar.
No elliptic existence or regularity is invoked. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
namespace SAQG.Full.Gravity.ProductScreen

def capRadiusProfile : ℝ→ℝ := coreRadius actualSmoothUnitCore.w (1/2)

theorem capRadiusProfile_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) capRadiusProfile :=
  smooth_material_gives_smooth_core_radius _ _ actualSmoothUnitCore_smooth

theorem capRadiusProfile_pos (r : ℝ) (hr : 0<r) : 0<capRadiusProfile r :=
  core_positive_radius actualSmoothUnitCore (1/2) r (by norm_num) (by norm_num) hr

/-- Below 1 the profile is literally flat, so the apparent 1/r
singularity is never evaluated as part of the physical integral. -/
def isoLogIntegrand (r : ℝ) : ℝ :=
  if r≤1 then 0 else (capRadiusProfile r)⁻¹-r⁻¹

theorem isoLogIntegrand_positive_formula (r : ℝ) (hr : 0<r) :
    isoLogIntegrand r=(capRadiusProfile r)⁻¹-r⁻¹ := by
  unfold isoLogIntegrand
  by_cases H : r≤1
  · rw [ite_eq_left H]
    have hS : capRadiusProfile r=r :=
      core_exact_centre actualSmoothUnitCore (1/2) r hr.le H
    rw [hS,sub_self]
  · rw [ite_eq_right H]

theorem isoLogIntegrand_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) isoLogIntegrand := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : 0<r
  · have D := ((capRadiusProfile_smooth.contDiffAt (x:=r)).inv
      (capRadiusProfile_pos r hr).ne').sub ((contDiffAt_id (x:=r)).inv hr.ne')
    apply D.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact isoLogIntegrand_positive_formula t ht
  · have Hr : r<1 := (le_of_not_gt hr).trans_lt zero_lt_one
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds Hr] with t ht
    exact ite_eq_left (show t<1 from ht).le

def isoLogCorrection (r : ℝ) : ℝ := ∫ t in (1:ℝ)..r,isoLogIntegrand t

theorem isoLogCorrection_hasDerivAt (r : ℝ) :
    HasDerivAt isoLogCorrection (isoLogIntegrand r) r := by
  have C := isoLogIntegrand_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt

theorem isoLogCorrection_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) isoLogCorrection := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨(fun r=>(isoLogCorrection_hasDerivAt r).differentiableAt),?_⟩
  rw [show deriv isoLogCorrection=isoLogIntegrand from
    funext fun r=>(isoLogCorrection_hasDerivAt r).deriv]
  exact isoLogIntegrand_smooth

theorem isoLogCorrection_zero_at_centre (r : ℝ) (hr : r≤1) :
    isoLogCorrection r=0 := by
  unfold isoLogCorrection
  rw [← (intervalIntegral.integral_zero (a:=(1:ℝ)) (b:=r) (μ:=volume) (E:=ℝ))]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_ge hr] at ht
  exact ite_eq_left ht.2

def isoRadialFactor (r : ℝ) : ℝ := Real.exp (isoLogCorrection r)
def isothermalRadius (r : ℝ) : ℝ := r*isoRadialFactor r

theorem isoRadialFactor_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) isoRadialFactor :=
  Real.contDiff_exp.comp isoLogCorrection_smooth

theorem isothermalRadius_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) isothermalRadius :=
  contDiff_id.mul isoRadialFactor_smooth

theorem isoRadialFactor_positive (r : ℝ) : 0 < isoRadialFactor r :=
  Real.exp_pos _

theorem isoRadialFactor_at_centre (r : ℝ) (hr : r≤1) : isoRadialFactor r=1 := by
  rw [isoRadialFactor,isoLogCorrection_zero_at_centre r hr,Real.exp_zero]

theorem isothermalRadius_at_centre (r : ℝ) (hr : r≤1) : isothermalRadius r=r := by
  rw [isothermalRadius,isoRadialFactor_at_centre r hr,mul_one]

theorem isothermalRadius_pos (r : ℝ) (hr : 0<r) : 0 < isothermalRadius r :=
  mul_pos hr (isoRadialFactor_positive r)

theorem actual_cap_isothermal_radius_ode (r : ℝ) (hr : 0<r) :
    HasDerivAt isothermalRadius (isothermalRadius r/capRadiusProfile r) r := by
  have E := (hasDerivAt_id r).mul (isoLogCorrection_hasDerivAt r).exp
  change HasDerivAt isothermalRadius
    (1*isoRadialFactor r+r*(Real.exp (isoLogCorrection r)*isoLogIntegrand r)) r at E
  rw [isoLogIntegrand_positive_formula r hr] at E
  convert E using 1
  unfold isothermalRadius isoRadialFactor
  field_simp [hr.ne',(capRadiusProfile_pos r hr).ne']
  ring

theorem actual_cap_isothermal_radius_increasing : StrictMono isothermalRadius := by
  apply strictMono_of_deriv_pos
  intro r
  by_cases hr : 0<r
  · rw [(actual_cap_isothermal_radius_ode r hr).deriv]
    exact div_pos (isothermalRadius_pos r hr) (capRadiusProfile_pos r hr)
  · have H : r<1 := (le_of_not_gt hr).trans_lt zero_lt_one
    have E : isothermalRadius =ᶠ[𝓝 r] (fun x=>x) := by
      filter_upwards [Iio_mem_nhds H] with q hq
      exact isothermalRadius_at_centre q (show q<1 from hq).le
    rw [E.deriv_eq]
    change 0<deriv id r
    rw [(hasDerivAt_id r).deriv]
    norm_num

def isoWeldScale : ℝ := isothermalRadius 3/(3+concreteWeldIntercept)^2

theorem isoWeldScale_pos : 0 < isoWeldScale := by
  unfold isoWeldScale
  exact div_pos (isothermalRadius_pos 3 (by norm_num))
    (sq_pos_of_pos (by linarith only [concreteWeldIntercept_bounds.1]))

private theorem isoWeldRatio_derivative (r : ℝ) (hr : 3≤r) :
    HasDerivAt (fun t=>isothermalRadius t/(t+concreteWeldIntercept)^2) 0 r := by
  have hr0 : 0<r := (by norm_num : (0:ℝ)<3).trans_le hr
  have hJ : 0<r+concreteWeldIntercept :=
    add_pos_of_pos_of_nonneg hr0 concreteWeldIntercept_bounds.1
  have hS : capRadiusProfile r=(r+concreteWeldIntercept)/2 := by
    unfold capRadiusProfile
    rw [concreteWeldRadius_metric_collar r hr,concreteWeldRadius_collar r (by linarith)]
  have E := (actual_cap_isothermal_radius_ode r hr0).div
    (((hasDerivAt_id r).add_const concreteWeldIntercept).pow 2) (pow_ne_zero 2 hJ.ne')
  rw [hS] at E
  convert E using 1
  · rfl
  · simp only [Pi.pow_apply,id_eq]
    field_simp [hJ.ne']
    ring

theorem actual_cap_isothermal_radius_weld_collar (r : ℝ) (hr : 3≤r) :
    isothermalRadius r=isoWeldScale*(concreteWeldRadius r)^2 := by
  let f := fun t=>isothermalRadius t/(t+concreteWeldIntercept)^2
  have H (t : ℝ) (T : t∈uIcc (3:ℝ) r) : HasDerivAt f 0 t := by
    rw [uIcc_of_le hr] at T
    exact isoWeldRatio_derivative t T.1
  have K := intervalIntegral.integral_eq_sub_of_hasDerivAt H
    (continuous_const.intervalIntegrable (μ:=volume) 3 r)
  rw [intervalIntegral.integral_zero] at K
  have h : f r=f 3 := sub_eq_zero.mp K.symm
  have hJ : 0<r+concreteWeldIntercept := by linarith only [hr,concreteWeldIntercept_bounds.1]
  rw [concreteWeldRadius_collar r (by linarith),← show f 3=isoWeldScale from rfl,←h]
  exact (div_mul_cancel₀ _ (pow_ne_zero 2 hJ.ne')).symm

#print axioms isoLogIntegrand_smooth
#print axioms isothermalRadius_smooth
#print axioms isothermalRadius_at_centre
#print axioms actual_cap_isothermal_radius_ode
#print axioms actual_cap_isothermal_radius_increasing
#print axioms actual_cap_isothermal_radius_weld_collar
end SAQG.Full.Gravity.ProductScreen
