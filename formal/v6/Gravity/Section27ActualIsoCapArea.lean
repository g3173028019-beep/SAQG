import Gravity.Section27PillowRadialLift
import Gravity.Section27WeldMeasureTransport

/-! Actual positive cap area, transported through its already verified
isothermal metric. The Jacobian follows from the full bilinear metric
identity at the genuine Fréchet derivative. No assumption of radial
test functions is made. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000
open Set Topology MeasureTheory
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen

theorem actual_planar_linear_det (L : (ℝ×ℝ)→L[ℝ](ℝ×ℝ)) :
    L.det=(L (1,0)).1*(L (0,1)).2-(L (0,1)).1*(L (1,0)).2 := by
  change LinearMap.det L.toLinearMap=_
  rw [←LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem actual_cap_radius_nonnegative (z : ℝ×ℝ) : 0≤cornerRad z :=
  Real.sqrt_nonneg _

theorem actual_cap_radius_sq (z : ℝ×ℝ) : (cornerRad z)^2=cornerNormSq z :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

def actualIsoBackRadius (w : ℝ×ℝ) : ℝ :=
  actualPillowRadius (cornerRad w/isoWeldScale)

def actualIsoCapInverse (w : ℝ×ℝ) : ℝ×ℝ :=
  cornerScale ((isoRadialFactor (actualIsoBackRadius w))⁻¹) w

theorem actual_iso_back_radius_recover (w : ℝ×ℝ) :
    isothermalRadius (actualIsoBackRadius w)=cornerRad w := by
  rw [actualIsoBackRadius,actual_pillow_radius_readback,mul_div_cancel₀ _ isoWeldScale_pos.ne']

theorem actual_iso_cap_inverse_radius (w : ℝ×ℝ) :
    cornerRad (actualIsoCapInverse w)=actualIsoBackRadius w := by
  unfold actualIsoCapInverse
  rw [corner_scale_rad _ (inv_nonneg.mpr (isoRadialFactor_positive _).le)]
  let r := actualIsoBackRadius w
  let a := isoRadialFactor r
  have E : r*a=cornerRad w := actual_iso_back_radius_recover w
  change a⁻¹*cornerRad w=r
  rw [←E,mul_comm r a,←mul_assoc,inv_mul_cancel₀ (isoRadialFactor_positive r).ne',one_mul]

theorem actual_iso_cap_inverse_right (w : ℝ×ℝ) :
    isothermalCapChart (actualIsoCapInverse w)=w := by
  rw [isothermalCapChart,actual_iso_cap_inverse_radius,actualIsoCapInverse]
  have h := (isoRadialFactor_positive (actualIsoBackRadius w)).ne'
  apply Prod.ext
  · simp only [cornerScale]
    rw [←mul_assoc,mul_inv_cancel₀ h,one_mul]
  · simp only [cornerScale]
    rw [←mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem actual_iso_back_radius_in_chart (z : ℝ×ℝ) :
    actualIsoBackRadius (isothermalCapChart z)=cornerRad z := by
  rw [actualIsoBackRadius,actual_cap_isothermal_chart_radius,actual_pillow_radius_at_iso]

theorem actual_iso_cap_inverse_left (z : ℝ×ℝ) :
    actualIsoCapInverse (isothermalCapChart z)=z := by
  rw [actualIsoCapInverse,actual_iso_back_radius_in_chart,isothermalCapChart]
  have h := (isoRadialFactor_positive (cornerRad z)).ne'
  apply Prod.ext
  · simp only [cornerScale]
    rw [←mul_assoc,inv_mul_cancel₀ h,one_mul]
  · simp only [cornerScale]
    rw [←mul_assoc,inv_mul_cancel₀ h,one_mul]

theorem actual_iso_cap_inverse_measurable : Measurable actualIsoCapInverse := by
  have hR : Continuous cornerRad := by unfold cornerRad cornerNormSq; fun_prop
  have hP : Continuous actualIsoBackRadius :=
    actual_pillow_radius_smooth.continuous.comp (hR.div_const _)
  have hA := (isoRadialFactor_smooth.continuous.comp hP).measurable.inv
  exact (hA.mul measurable_fst).prodMk (hA.mul measurable_snd)

def ActualIsoCapDisc : Set (ℝ×ℝ) := {w | cornerRad w≤ isothermalRadius 4}

def actualIsoCapAreaWeight (w : ℝ×ℝ) : ℝ :=
  (capConformalWeight (actualIsoBackRadius w))^2

def actualIsoCapArea : Measure (ℝ×ℝ) :=
  (volume.restrict ActualIsoCapDisc).withDensity (fun w=>ENNReal.ofReal (actualIsoCapAreaWeight w))

theorem actual_cap_iso_image_exact_disc :
    isothermalCapChart '' capAreaDisk=ActualIsoCapDisc := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    change cornerRad (isothermalCapChart z)≤ isothermalRadius 4
    rw [actual_cap_isothermal_chart_radius]
    apply actual_cap_isothermal_radius_increasing.monotone
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num,hz⟩
  · intro hw
    refine ⟨actualIsoCapInverse w,?_,actual_iso_cap_inverse_right w⟩
    have hR : cornerRad (actualIsoCapInverse w)≤ 4 := by
      rw [actual_iso_cap_inverse_radius]
      apply actual_cap_isothermal_radius_increasing.le_iff_le.mp
      rw [actual_iso_back_radius_recover]
      exact hw
    exact ((Real.sqrt_le_iff).mp hR).2

theorem actual_cap_iso_area_jacobian (z : ℝ×ℝ) :
    concreteCapAreaWeight z=
      |(fderiv ℝ isothermalCapChart z).det| * actualIsoCapAreaWeight (isothermalCapChart z) := by
  let L := fderiv ℝ isothermalCapChart z
  let a := (capConformalWeight (cornerRad z))^2
  have h00 := actual_cap_isothermal_metric_pullback z capE₀ capE₀
  have h01 := actual_cap_isothermal_metric_pullback z capE₀ capE₁
  have h11 := actual_cap_isothermal_metric_pullback z capE₁ capE₁
  have hDet : concreteCapAreaDet z=(a*L.det)^2 := by
    unfold concreteCapAreaDet
    rw [h00,h01,h11]
    change (a*flatDot (L capE₀) (L capE₀))*(a*flatDot (L capE₁) (L capE₁))-
      (a*flatDot (L capE₀) (L capE₁))^2=(a*L.det)^2
    rw [actual_planar_linear_det]
    unfold flatDot capE₀ capE₁
    ring
  rw [concreteCapAreaWeight,hDet,Real.sqrt_sq_eq_abs,abs_mul,
    abs_of_nonneg (show 0≤a from sq_nonneg _),actualIsoCapAreaWeight,
    actual_iso_back_radius_in_chart]
  exact mul_comm _ _

theorem actual_native_cap_isothermal_area_transport :
    Measure.map isothermalCapChart capAreaCartesian=actualIsoCapArea := by
  have hDiff : Differentiable ℝ isothermalCapChart :=
    actual_cap_isothermal_chart_smooth.differentiable (by simp)
  have h := actual_chart_pushforward_withDensity_by_Jacobian capAreaDisk
    actual_cap_area_disk_measurable isothermalCapChart
    actual_cap_isothermal_chart_smooth.continuous.measurable
    ((Function.LeftInverse.injective actual_iso_cap_inverse_left).injOn)
    (fderiv ℝ isothermalCapChart) (fun x _=>(hDiff x).hasFDerivAt.hasFDerivWithinAt)
    (fun z=>ENNReal.ofReal (concreteCapAreaWeight z))
    (fun w=>ENNReal.ofReal (actualIsoCapAreaWeight w)) (fun z _=>by
      rw [actual_cap_iso_area_jacobian,ENNReal.ofReal_mul (abs_nonneg _)])
  rw [actual_cap_iso_image_exact_disc] at h
  exact h

#print axioms actual_planar_linear_det
#print axioms actual_iso_cap_inverse_right
#print axioms actual_iso_cap_inverse_left
#print axioms actual_iso_cap_inverse_measurable
#print axioms actual_cap_iso_image_exact_disc
#print axioms actual_cap_iso_area_jacobian
#print axioms actual_native_cap_isothermal_area_transport
end SAQG.Full.Gravity.ProductScreen
