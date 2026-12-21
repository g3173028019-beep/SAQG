import Gravity.Section27CapIsothermalRadius
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Actual local isothermal coordinates of the resolved §27 cap. The
Cartesian direction formula is checked against the true Fréchet
derivative; local inverses come from nonsingularity of the actual metric
pullback. The weld annulus is the old chart times a fixed positive
constant. No weak-to-smooth result for the Poisson PDE is asserted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter Topology
namespace SAQG.Full.Gravity.ProductScreen

def isothermalCapChart (z : ℝ×ℝ) : ℝ×ℝ :=
  cornerScale (isoRadialFactor (cornerRad z)) z

def isothermalCapTangent (z v : ℝ×ℝ) : ℝ×ℝ :=
  let r := cornerRad z
  let a := isoRadialFactor r
  let b := a*isoLogIntegrand r*radialForm z v
  cornerScale a v + cornerScale b z

def capConformalWeight (r : ℝ) : ℝ :=
  if r≤0 then 1 else capRadiusProfile r / isothermalRadius r

theorem actual_cap_isothermal_chart_centre (z : ℝ×ℝ) (hz : cornerRad z≤1) :
    isothermalCapChart z=z := by
  simp [isothermalCapChart,isoRadialFactor_at_centre _ hz,cornerScale]

theorem actual_cap_isothermal_chart_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) isothermalCapChart := by
  have N : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cornerNormSq := by
    unfold cornerNormSq
    fun_prop
  have Rc : Continuous cornerRad := Real.continuous_sqrt.comp N.continuous
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : cornerNormSq z=0
  · have r0 : cornerRad z=0 := by rw [cornerRad,hz,Real.sqrt_zero]
    apply (contDiffAt_id (x:=z)).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt Rc continuous_const).mem_nhds (by rw [r0]; norm_num : cornerRad z<1)]
      with q hq
    exact actual_cap_isothermal_chart_centre q (show cornerRad q<1 from hq).le
  · have R : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cornerRad z := N.contDiffAt.sqrt hz
    have A := isoRadialFactor_smooth.contDiffAt.comp z R
    exact (A.mul contDiff_fst.contDiffAt).prodMk (A.mul contDiff_snd.contDiffAt)

private theorem cornerNormSq_nonneg (z : ℝ×ℝ) : 0≤cornerNormSq z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem cap_corner_scale_rad (z : ℝ×ℝ) (a : ℝ) (ha : 0≤a) :
    cornerRad (cornerScale a z)=a*cornerRad z := by
  have h : cornerNormSq (cornerScale a z)=a^2*cornerNormSq z := by
    unfold cornerNormSq cornerScale
    ring
  unfold cornerRad
  rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha]

theorem actual_cap_isothermal_chart_radius (z : ℝ×ℝ) :
    cornerRad (isothermalCapChart z)=isothermalRadius (cornerRad z) := by
  unfold isothermalCapChart isothermalRadius
  rw [cap_corner_scale_rad _ _ (isoRadialFactor_positive _).le,mul_comm]

theorem actual_cap_isothermal_chart_weld (z : ℝ×ℝ) (hz : 3≤cornerRad z) :
    isothermalCapChart z=cornerScale isoWeldScale (actual_cap_disk_weld z) := by
  have r : 0<cornerRad z := (by norm_num : (0:ℝ)<3).trans_le hz
  have E := actual_cap_isothermal_radius_weld_collar (cornerRad z) hz
  have A : isoRadialFactor (cornerRad z)=
      isoWeldScale*(concreteWeldRadius (cornerRad z))^2/cornerRad z := by
    apply (eq_div_iff r.ne').2
    simpa only [isothermalRadius,mul_comm] using E
  unfold isothermalCapChart actual_cap_disk_weld capWeldFactor
  rw [A,ite_eq_right r.ne']
  apply Prod.ext <;> simp only [cornerScale] <;> ring

private theorem radial_iso_tangent (z v : ℝ×ℝ) (hz : 0<cornerNormSq z) :
    radialForm (isothermalCapChart z) (isothermalCapTangent z v)=
      isothermalRadius (cornerRad z)/capRadiusProfile (cornerRad z)*radialForm z v := by
  let r := cornerRad z
  let a := isoRadialFactor r
  let b := a*isoLogIntegrand r*radialForm z v
  have hr : 0<r := Real.sqrt_pos.2 hz
  have ha : 0<a := isoRadialFactor_positive r
  have hs : 0<capRadiusProfile r := capRadiusProfile_pos r hr
  have R : r^2=cornerNormSq z := Real.sq_sqrt hz.le
  have F : radialForm (cornerScale a z) (cornerScale a v+cornerScale b z)=
      a*radialForm z v+b*r := by
    have E : flatDot (cornerScale a z) (cornerScale a v+cornerScale b z)=
        a^2*flatDot z v+a*b*cornerNormSq z := by
      simp only [cornerScale,flatDot,cornerNormSq,Prod.fst_add,Prod.snd_add]
      ring
    change flatDot (cornerScale a z) (cornerScale a v+cornerScale b z)/
      cornerRad (cornerScale a z)= a*(flatDot z v/r)+b*r
    rw [E,cap_corner_scale_rad z a ha.le,←R]
    change (a^2*flatDot z v+a*b*r^2)/(a*r)=a*(flatDot z v/r)+b*r
    field_simp [ha.ne',hr.ne']
  change radialForm (cornerScale a z) (cornerScale a v+cornerScale b z)=_
  rw [F]
  unfold b
  rw [isoLogIntegrand_positive_formula r hr]
  change a*radialForm z v+a*((capRadiusProfile r)⁻¹-r⁻¹)*radialForm z v*r=
    (r*a)/capRadiusProfile r*radialForm z v
  field_simp [hr.ne',hs.ne']
  ring

private theorem angular_iso_tangent (z v : ℝ×ℝ) (hz : 0<cornerNormSq z) :
    angularForm (isothermalCapChart z) (isothermalCapTangent z v)=angularForm z v :=
  actual_weld_radial_rescale_preserves_angle z v _ _ (isoRadialFactor_positive _).ne' hz.ne'

theorem actual_cap_isothermal_tangent_derivative (z v : ℝ×ℝ) :
    HasDerivAt (fun t=>isothermalCapChart (flatCornerLine z v t)) (isothermalCapTangent z v) 0 := by
  have E0 : flatCornerLine z v 0=z := by simp [flatCornerLine]
  have x := ((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add z.1
  have y := ((hasDerivAt_id (0:ℝ)).mul_const v.2).const_add z.2
  have vx : HasDerivAt (fun t=>(flatCornerLine z v t).1) v.1 0 := by
    simpa [flatCornerLine,id_eq,mul_comm,one_mul] using x
  have vy : HasDerivAt (fun t=>(flatCornerLine z v t).2) v.2 0 := by
    simpa [flatCornerLine,id_eq,mul_comm,one_mul] using y
  have line := HasDerivAt.prodMk vx vy
  have H : HasDerivAt (flatCornerLine z v) v 0 := by
    simpa only [Prod.mk.eta] using line
  by_cases hz : 0<cornerNormSq z
  · have R := actual_corner_radial_velocity z v hz
    have A := (isoLogCorrection_hasDerivAt (cornerRad z)).exp
    have a := A.comp_of_eq 0 R (congrArg cornerRad E0).symm
    change HasDerivAt (fun t=>isoRadialFactor (cornerRad (flatCornerLine z v t)))
      (isoRadialFactor (cornerRad z)*isoLogIntegrand (cornerRad z)*radialForm z v) 0 at a
    have J := HasDerivAt.prodMk (a.mul vx) (a.mul vy)
    rw [E0] at J
    convert J using 1
    · rfl
    · apply Prod.ext <;> simp only [isothermalCapTangent,cornerScale,Prod.fst_add,Prod.snd_add] <;> ring
  · have zn : cornerNormSq z=0 := le_antisymm (le_of_not_gt hz) (cornerNormSq_nonneg z)
    have zr : cornerRad z=0 := by rw [cornerRad,zn,Real.sqrt_zero]
    have C : Continuous (fun t=>cornerRad (flatCornerLine z v t)) := by
      unfold cornerRad cornerNormSq flatCornerLine
      fun_prop
    have O : cornerRad (flatCornerLine z v 0)<1 := by rw [E0,zr]; norm_num
    have Q : (fun t=>isothermalCapChart (flatCornerLine z v t)) =ᶠ[𝓝 (0:ℝ)] flatCornerLine z v := by
      filter_upwards [(isOpen_lt C continuous_const).mem_nhds O] with t T
      exact actual_cap_isothermal_chart_centre _ (show cornerRad (flatCornerLine z v t)<1 from T).le
    have V : isothermalCapTangent z v=v := by
      simp [isothermalCapTangent,zr,isoRadialFactor_at_centre 0 (by norm_num),
        isoLogIntegrand,cornerScale]
    rw [V]
    exact H.congr_of_eventuallyEq Q

theorem actual_cap_isothermal_fderiv_apply (z v : ℝ×ℝ) :
    fderiv ℝ isothermalCapChart z v=isothermalCapTangent z v := by
  have F := ((actual_cap_isothermal_chart_smooth.contDiffAt (x:=z)).differentiableAt (by simp)).hasFDerivAt
  have x := ((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add z.1
  have y := ((hasDerivAt_id (0:ℝ)).mul_const v.2).const_add z.2
  have D : HasDerivAt (flatCornerLine z v) v 0 := by
    change HasDerivAt (fun t : ℝ=>(z.1+t*v.1,z.2+t*v.2)) v 0
    simpa only [id_eq,one_mul,Prod.mk.eta] using HasDerivAt.prodMk x y
  have h : flatCornerLine z v 0=z := by simp [flatCornerLine]
  have A := F.comp_hasDerivAt_of_eq 0 D h.symm
  exact A.unique (actual_cap_isothermal_tangent_derivative z v)

theorem actual_cap_isothermal_metric_pullback (z v w : ℝ×ℝ) :
    concreteCapMetric z v w=(capConformalWeight (cornerRad z))^2*
      flatDot (fderiv ℝ isothermalCapChart z v) (fderiv ℝ isothermalCapChart z w) := by
  rw [actual_cap_isothermal_fderiv_apply,actual_cap_isothermal_fderiv_apply]
  by_cases hz : 0<cornerNormSq z
  · let r := cornerRad z
    let R := isothermalRadius r
    let S := capRadiusProfile r
    have hR : 0<R := isothermalRadius_pos r (Real.sqrt_pos.2 hz)
    have hS : 0<S := capRadiusProfile_pos r (Real.sqrt_pos.2 hz)
    have hr0 : 0<cornerRad z := Real.sqrt_pos.2 hz
    have hrad : cornerRad (isothermalCapChart z)=R := actual_cap_isothermal_chart_radius z
    have hnorm : 0<cornerNormSq (isothermalCapChart z) := by
      by_contra! H
      have Q := le_antisymm H (cornerNormSq_nonneg (isothermalCapChart z))
      simp [cornerRad,Q] at hrad
      exact hR.ne' hrad.symm
    rw [←actual_cartesian_polar_metric_identity _ _ _ hnorm,
      radial_iso_tangent z v hz,radial_iso_tangent z w hz,
      angular_iso_tangent z v hz,angular_iso_tangent z w hz,hrad,
      capConformalWeight,ite_eq_right hr0.not_ge,
      concreteCapMetric,ite_eq_right hz.ne']
    change radialForm z v*radialForm z w+S^2*(angularForm z v*angularForm z w)=
      (S/R)^2*((R/S*radialForm z v)*(R/S*radialForm z w)+R^2*(angularForm z v*angularForm z w))
    field_simp [hR.ne',hS.ne']
  · have H : cornerNormSq z=0 := le_antisymm (le_of_not_gt hz) (cornerNormSq_nonneg z)
    have zr : cornerRad z=0 := by rw [cornerRad,H,Real.sqrt_zero]
    simp [concreteCapMetric,H,capConformalWeight,isothermalCapTangent,zr,
      isoRadialFactor_at_centre 0 (by norm_num),isoLogIntegrand,cornerScale,flatDot]

/-- Nonsingularity follows from positive definiteness of the actual
cap tensor, not a separately supplied coordinate Jacobian. -/
theorem actual_cap_isothermal_fderiv_injective (z : ℝ×ℝ) :
    Function.Injective (fderiv ℝ isothermalCapChart z) := by
  intro v w E
  by_contra h
  have H := actual_concrete_cap_metric_positive z (v-w) (sub_ne_zero.mpr h)
  have K : fderiv ℝ isothermalCapChart z (v-w)=0 := by rw [map_sub,E,sub_self]
  rw [actual_cap_isothermal_metric_pullback,K] at H
  simp [flatDot] at H

private def actualIsoChartLinearEquiv (z : ℝ×ℝ) : (ℝ×ℝ) ≃L[ℝ] (ℝ×ℝ) :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ isothermalCapChart z).toLinearMap
    (actual_cap_isothermal_fderiv_injective z)).toContinuousLinearEquiv

private theorem actualIsoChartLinearEquiv_fderiv (z : ℝ×ℝ) :
    (actualIsoChartLinearEquiv z : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ))=
      fderiv ℝ isothermalCapChart z := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- The already smooth actual map has a smooth local inverse at every
cap point, including the origin. This is the ordinary inverse function
theorem, not an elliptic regularity assertion. -/
theorem actual_cap_isothermal_has_smooth_local_inverse (z : ℝ×ℝ) :
    ∃ E : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ),
      z∈E.source ∧ (E : (ℝ×ℝ)→(ℝ×ℝ))=isothermalCapChart ∧
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) E.symm (isothermalCapChart z) := by
  have H := actual_cap_isothermal_chart_smooth.contDiffAt (x:=z)
  have D : HasFDerivAt isothermalCapChart
      (actualIsoChartLinearEquiv z : (ℝ×ℝ)→L[ℝ](ℝ×ℝ)) z := by
    rw [actualIsoChartLinearEquiv_fderiv]
    exact (H.differentiableAt (by simp)).hasFDerivAt
  exact ⟨H.toOpenPartialHomeomorph isothermalCapChart D (by simp),
    H.mem_toOpenPartialHomeomorph_source D (by simp),rfl,H.to_localInverse D (by simp)⟩

/-- In the two new Cartesian coordinates the metric is λ²I. Its
geometric divergence coefficient sqrt(det h) h⁻¹ is exactly I. -/
theorem actual_cap_isothermal_unit_conductivity (z : ℝ×ℝ) (i j : Fin 2) :
    let weight := capConformalWeight (cornerRad z)
    Real.sqrt (weight^2*weight^2)*(if i=j then (weight^2)⁻¹ else 0)=if i=j then 1 else 0 := by
  intro weight
  have h : 0<weight := by
    unfold weight capConformalWeight
    by_cases H : cornerRad z≤0
    · rw [ite_eq_left H]; norm_num
    · have R := lt_of_not_ge H
      rw [ite_eq_right H]
      exact div_pos (capRadiusProfile_pos _ R) (isothermalRadius_pos _ R)
  rw [←pow_two,Real.sqrt_sq (sq_nonneg _)]
  by_cases E : i=j
  · simp only [ite_eq_left E,mul_inv_cancel₀ (pow_ne_zero 2 h.ne')]
  · simp only [ite_eq_right E,mul_zero]

#print axioms actual_cap_isothermal_chart_centre
#print axioms actual_cap_isothermal_chart_smooth
#print axioms actual_cap_isothermal_chart_radius
#print axioms actual_cap_isothermal_chart_weld
#print axioms actual_cap_isothermal_fderiv_apply
#print axioms actual_cap_isothermal_metric_pullback
#print axioms actual_cap_isothermal_fderiv_injective
#print axioms actual_cap_isothermal_has_smooth_local_inverse
#print axioms actual_cap_isothermal_unit_conductivity
end SAQG.Full.Gravity.ProductScreen
