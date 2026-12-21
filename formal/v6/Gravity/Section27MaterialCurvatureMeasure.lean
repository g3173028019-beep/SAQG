import Gravity.Section27QuietAreaCap

/-! Original §27 measure equation on the genuine four-cap quotient
(main.tex 7497). The normalized material distribution is actual
w(rho) d rho d phi/(2*pi) on each real cap chart, pushed to that same
screen. Each actual K dA polar curvature measure is pi times that
material measure. Thus the calibrated 2F curvature law is a literal
measure equality, not just an equality of four deficits. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen

local instance materialCurvatureBorelMeasurable : MeasurableSpace FourCoreScreen :=
  borel FourCoreScreen
local instance materialCurvatureBorelSpace : BorelSpace FourCoreScreen := ⟨rfl⟩

def materialRadialMeasure : Measure ℝ :=
  (volume.restrict (Ioc (0:ℝ) 4)).withDensity (fun ρ=>ENNReal.ofReal (actualSmoothUnitCore.w ρ))

def materialCapUnnormalized (v : Bool×Bool) : Measure FourCoreScreen :=
  Measure.map (actual_cap_to_four_screen v) (materialRadialMeasure.prod actual_cap_angular_measure)

def actualCapUnitMaterial (v : Bool×Bool) : Measure FourCoreScreen :=
  ENNReal.ofReal (1/(2*Real.pi)) • materialCapUnnormalized v

def actualFourUnitMaterial : Measure FourCoreScreen := Measure.sum actualCapUnitMaterial

theorem actual_material_radial_measure_mass : materialRadialMeasure univ=1 := by
  let w := actualSmoothUnitCore.w
  have hCont : Continuous w := actualSmoothUnitCore.smooth
  have hInt : Integrable w (volume.restrict (Ioc (0:ℝ) 4)) := by
    change IntegrableOn w (Ioc (0:ℝ) 4) volume
    simpa only [uIoc_of_le (by norm_num : (0:ℝ)≤4)] using (hCont.intervalIntegrable (μ:=volume) 0 4).1
  have hn : 0≤ᵐ[volume.restrict (Ioc (0:ℝ) 4)] w :=
    ae_of_all _ actualSmoothUnitCore.nonneg
  unfold materialRadialMeasure
  change (volume.restrict (Ioc (0:ℝ) 4)).withDensity (fun ρ=>ENNReal.ofReal (w ρ)) univ=1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hInt hn,
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤4)]
  change ENNReal.ofReal (coreArea actualSmoothUnitCore.w 4)=1
  rw [core_area_exterior actualSmoothUnitCore (show actualSmoothUnitCore.b≤4 by norm_num [actualSmoothUnitCore]),
    ENNReal.ofReal_one]

private instance actual_material_cap_angular_finite : IsFiniteMeasure actual_cap_angular_measure := ⟨by
  rw [actual_cap_angular_measure,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top⟩

theorem actual_cap_unit_material_normalized (v : Bool×Bool) : actualCapUnitMaterial v univ=1 := by
  rw [actualCapUnitMaterial,Measure.smul_apply,smul_eq_mul,materialCapUnnormalized,
    Measure.map_apply (actual_cap_to_four_screen_continuous v).measurable MeasurableSet.univ,
    preimage_univ,←univ_prod_univ,Measure.prod_prod,actual_material_radial_measure_mass,one_mul,
    actual_cap_angular_measure,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,
    sub_zero,←ENNReal.ofReal_mul (by positivity)]
  have hx : 1/(2*Real.pi)*(2*Real.pi)=1 :=
    div_mul_cancel₀ 1 (mul_ne_zero (by norm_num) Real.pi_pos.ne')
  rw [hx,ENNReal.ofReal_one]

theorem actual_cap_material_concentrated_on_its_real_patch (v : Bool×Bool) :
    actualCapUnitMaterial v (actualQuietCapPatch v)ᶜ=0 := by
  rw [actualCapUnitMaterial,Measure.smul_apply,smul_eq_mul,materialCapUnnormalized,
    Measure.map_apply (actual_cap_to_four_screen_continuous v).measurable
      (actual_quiet_cap_patch_measurable v).compl]
  have h : actual_cap_to_four_screen v ⁻¹' (actualQuietCapPatch v)ᶜ=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact hq (((actual_four_core_screen_chart v.1 v.2).symm (actual_cap_polar_point q)).property)
  rw [h,measure_empty,mul_zero]

theorem actual_cap_radial_curvature_is_half_material :
    actual_cap_radial_curvature_measure = ENNReal.ofReal (1/2:ℝ) • materialRadialMeasure := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 4)
  let w := fun ρ=>ENNReal.ofReal (actualSmoothUnitCore.w ρ)
  have he : (fun ρ=>ENNReal.ofReal (actual_cap_curvature_density ρ)) =ᵐ[μ]
      ENNReal.ofReal (1/2:ℝ) • w := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) 4) measurableSet_Ioc] with ρ hρ
    rw [actual_cap_curvature_density,actual_core_gaussian_density actualSmoothUnitCore
      (1/2) ρ (by norm_num) (by norm_num) hρ.1]
    simp only [w,Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_mul (show (0:ℝ)≤1/2 by norm_num)]
  change μ.withDensity (fun ρ=>ENNReal.ofReal (actual_cap_curvature_density ρ)) =
    ENNReal.ofReal (1/2:ℝ) • μ.withDensity w
  rw [withDensity_congr_ae he,withDensity_smul' _ _ ENNReal.ofReal_ne_top]

theorem actual_cap_curvature_is_pi_times_normalized_material (v : Bool×Bool) :
    actual_cap_curvature_measure v=ENNReal.ofReal Real.pi • actualCapUnitMaterial v := by
  have h : ENNReal.ofReal Real.pi * ENNReal.ofReal (1/(2*Real.pi)) = ENNReal.ofReal (1/2:ℝ) := by
    rw [←ENNReal.ofReal_mul Real.pi_pos.le]
    congr 1
    field_simp [Real.pi_pos.ne'] <;> ring
  rw [actual_cap_curvature_measure,actual_cap_radial_curvature_is_half_material,
    Measure.prod_smul_left,Measure.map_smul _ (actual_cap_to_four_screen_continuous v).measurable.aemeasurable,
    actualCapUnitMaterial,smul_smul,h]
  rfl

theorem original_four_core_material_curvature_balance
    (F J : ℝ) (hJ : 0≤J) (hF : F=2*J/(4*Real.pi)) :
    ENNReal.ofReal (2*F) • actual_full_specimen_curvature_measure =
      ENNReal.ofReal J • actualFourUnitMaterial := by
  have hF0 : 0≤2*F := by rw [hF]; positivity
  have hc : (2*F)*Real.pi=J := by
    rw [hF]
    field_simp [Real.pi_pos.ne'] <;> ring
  have hcoe : ENNReal.ofReal (2*F) * ENNReal.ofReal Real.pi=ENNReal.ofReal J := by
    rw [←ENNReal.ofReal_mul hF0,hc]
  ext B hB
  rw [Measure.smul_apply,Measure.smul_apply,actual_full_specimen_curvature_measure,
    actualFourUnitMaterial,Measure.sum_apply _ hB,Measure.sum_apply _ hB,tsum_fintype,tsum_fintype]
  simp only [smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [actual_cap_curvature_is_pi_times_normalized_material,Measure.smul_apply,smul_eq_mul,←mul_assoc,hcoe]

#print axioms actual_material_radial_measure_mass
#print axioms actual_cap_unit_material_normalized
#print axioms actual_cap_material_concentrated_on_its_real_patch
#print axioms actual_cap_radial_curvature_is_half_material
#print axioms actual_cap_curvature_is_pi_times_normalized_material
#print axioms original_four_core_material_curvature_balance
end SAQG.Full.Gravity.ProductScreen
