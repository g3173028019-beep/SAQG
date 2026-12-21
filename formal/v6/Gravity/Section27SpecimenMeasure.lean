import Gravity.Section27ResolvedSpecimen
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Global curvature measure of the explicitly glued four-cap specimen.
Each summand is an actual pushforward to the original spherical quotient
of the measured polar K·S density in the true chart. The flat exterior
has zero curvature measure; no arbitrary Gauss--Bonnet theorem is used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

local instance : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance : BorelSpace FourCoreScreen := ⟨rfl⟩

def capPolarRadius (q : ℝ×ℝ) : ℝ := max 0 (min 4 q.1)

def actual_cap_polar_point (q : ℝ×ℝ) : CornerDisc 4 :=
  ⟨(capPolarRadius q*Real.cos q.2,capPolarRadius q*Real.sin q.2),by
    change (capPolarRadius q*Real.cos q.2)^2+(capPolarRadius q*Real.sin q.2)^2≤(4:ℝ)^2
    have h : 0≤capPolarRadius q := le_max_left _ _
    have h' : capPolarRadius q≤4 := max_le (by norm_num) (min_le_left _ _)
    have he : (capPolarRadius q*Real.cos q.2)^2+(capPolarRadius q*Real.sin q.2)^2=
        (capPolarRadius q)^2 := by
      linear_combination (capPolarRadius q)^2*(Real.cos_sq_add_sin_sq q.2)
    rw [he]
    exact pow_le_pow_left₀ h h' 2⟩

theorem actual_cap_polar_point_continuous : Continuous actual_cap_polar_point := by
  apply Continuous.subtype_mk
  have h : Continuous capPolarRadius := continuous_const.max (continuous_const.min continuous_fst)
  exact (h.mul (Real.continuous_cos.comp continuous_snd)).prodMk
    (h.mul (Real.continuous_sin.comp continuous_snd))

def actual_cap_to_four_screen (v : Bool×Bool) (q : ℝ×ℝ) : FourCoreScreen :=
  ((actual_four_core_screen_chart v.1 v.2).symm (actual_cap_polar_point q)).val

theorem actual_cap_to_four_screen_continuous (v : Bool×Bool) :
    Continuous (actual_cap_to_four_screen v) :=
  continuous_subtype_val.comp
    ((actual_four_core_screen_chart v.1 v.2).symm.continuous.comp actual_cap_polar_point_continuous)

def actual_cap_curvature_density (ρ : ℝ) : ℝ :=
  radialGaussian (coreRadius actualSmoothUnitCore.w (1/2)) ρ*
    coreRadius actualSmoothUnitCore.w (1/2) ρ

def actual_cap_radial_curvature_measure : Measure ℝ :=
  (volume.restrict (Ioc (0:ℝ) 4)).withDensity
    (fun ρ=>ENNReal.ofReal (actual_cap_curvature_density ρ))

def actual_cap_angular_measure : Measure ℝ :=
  volume.restrict (Ioc (0:ℝ) (2*Real.pi))

theorem actual_cap_radial_curvature_measure_mass :
    actual_cap_radial_curvature_measure univ=ENNReal.ofReal (1/2:ℝ) := by
  rw [actual_cap_radial_curvature_measure,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hEq : (fun ρ=>ENNReal.ofReal (actual_cap_curvature_density ρ)) =ᵐ[
        volume.restrict (Ioc (0:ℝ) 4)] (fun ρ=>ENNReal.ofReal ((1/2:ℝ)*actualSmoothUnitCore.w ρ)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with ρ hρ
    rw [actual_cap_curvature_density,
      actual_core_gaussian_density actualSmoothUnitCore (1/2) ρ (by norm_num) (by norm_num) hρ.1]
  rw [lintegral_congr_ae hEq]
  have hC : Continuous (fun ρ=>(1/2:ℝ)*actualSmoothUnitCore.w ρ) :=
    actualSmoothUnitCore.smooth.const_mul _
  have hI := hC.intervalIntegrable (μ:=volume) 0 4
  have hR : Integrable (fun ρ=>(1/2:ℝ)*actualSmoothUnitCore.w ρ) (volume.restrict (Ioc 0 4)) := by
    change IntegrableOn (fun ρ=>(1/2:ℝ)*actualSmoothUnitCore.w ρ) (Ioc (0:ℝ) 4) volume
    simpa only [uIoc_of_le (by norm_num : (0:ℝ)≤4)] using hI.1
  have hn : 0≤ᵐ[volume.restrict (Ioc (0:ℝ) 4)] fun ρ=>(1/2:ℝ)*actualSmoothUnitCore.w ρ :=
    ae_of_all _ (fun ρ=>mul_nonneg (by norm_num) (actualSmoothUnitCore.nonneg ρ))
  rw [←ofReal_integral_eq_lintegral_ofReal hR hn,
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤4),
    intervalIntegral.integral_const_mul,←coreArea,
    core_area_exterior actualSmoothUnitCore (show actualSmoothUnitCore.b≤4 by norm_num [actualSmoothUnitCore]),
    mul_one]

def actual_cap_curvature_measure (v : Bool×Bool) : Measure FourCoreScreen :=
  Measure.map (actual_cap_to_four_screen v)
    (actual_cap_radial_curvature_measure.prod actual_cap_angular_measure)

theorem actual_cap_curvature_measure_mass (v : Bool×Bool) :
    actual_cap_curvature_measure v univ=ENNReal.ofReal Real.pi := by
  letI : IsFiniteMeasure actual_cap_angular_measure := ⟨by
    rw [actual_cap_angular_measure,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  rw [actual_cap_curvature_measure,
    Measure.map_apply (actual_cap_to_four_screen_continuous v).measurable MeasurableSet.univ,
    Set.preimage_univ,←Set.univ_prod_univ,Measure.prod_prod,
    actual_cap_radial_curvature_measure_mass,actual_cap_angular_measure,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,sub_zero,
    ←ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

def actual_full_specimen_curvature_measure : Measure FourCoreScreen :=
  Measure.sum actual_cap_curvature_measure

theorem actual_full_specimen_curvature_measure_mass :
    actual_full_specimen_curvature_measure univ=ENNReal.ofReal (4*Real.pi) := by
  rw [actual_full_specimen_curvature_measure,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [actual_cap_curvature_measure_mass,Finset.sum_const,Finset.card_univ,
    Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
  norm_num [ENNReal.ofReal_mul (show (0:ℝ)≤4 by norm_num)]

#print axioms actual_cap_polar_point_continuous
#print axioms actual_cap_radial_curvature_measure_mass
#print axioms actual_cap_curvature_measure_mass
#print axioms actual_full_specimen_curvature_measure_mass
end SAQG.Full.Gravity.ProductScreen
