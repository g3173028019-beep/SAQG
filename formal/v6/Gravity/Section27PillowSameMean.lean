import Gravity.Section27PillowTorusMean
import Gravity.Section27ActualAngularCapArea
import Gravity.Section27OriginalFlatSheetArea
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The zero Fourier mode is derived against the **same** quiet area
as the annular physical pulse, including the actual two sheet exteriors.
Reconstructed after workspace loss. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set MeasureTheory
open SAQG.Gravity.Section27Fourier
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 360000

local instance pillowSameMeanCircleVolume : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance pillowSameMeanCircleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance sameMeanBorel : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance sameMeanBorelSpace : BorelSpace FourCoreScreen := ⟨rfl⟩

private theorem actual_weld_lift_radius_bounds :
    0≤concreteWeldRadius 4 ∧ concreteWeldRadius 4≤16 := by
  rw [concreteWeldRadius_collar 4 (by norm_num)]
  exact ⟨by linarith [concreteWeldIntercept_bounds.1],by linarith [concreteWeldIntercept_bounds.2]⟩

private theorem actual_weld_radius_four_readback :
    isothermalRadius 4/isoWeldScale=(concreteWeldRadius 4)^2 := by
  rw [actual_cap_isothermal_radius_weld_collar 4 (by norm_num),mul_div_cancel_left₀ _ isoWeldScale_pos.ne']

private theorem actual_weld_inner_le_outer :
    (concreteWeldRadius 3)^2≤(concreteWeldRadius 4)^2 := by
  apply (sq_le_sq₀ _ actual_weld_lift_radius_bounds.1).2
    (concreteWeldRadius_increasing.monotone (by norm_num))
  rw [concreteWeldRadius_collar 3 (by norm_num)]
  linarith [concreteWeldIntercept_bounds.1]

private theorem actual_weld_outer_one_le : (1:ℝ)≤(concreteWeldRadius 4)^2 := by
  rw [concreteWeldRadius_collar 4 (by norm_num)]
  nlinarith [concreteWeldIntercept_bounds.1,sq_nonneg concreteWeldIntercept]

private theorem actual_weld_weight_correction_cutoff (s : ℝ)
    (H : (concreteWeldRadius 4)^2≤s) : actualPillowWeightCorrection s=0 := by
  unfold actualPillowWeightCorrection
  rw [(actual_pillow_cap_weight_and_label_match_flat s (actual_weld_inner_le_outer.trans H)).1,sub_self]

private theorem actual_weld_annular_weighted_cutoff (s : ℝ)
    (H : (concreteWeldRadius 4)^2≤s) : actualPillowAnnularWeighted s=0 := by
  unfold actualPillowAnnularWeighted
  rw [(actual_pillow_cap_weight_and_label_match_flat s (actual_weld_inner_le_outer.trans H)).2,
    actual_annular_cutoff_zero_inner_or_outer (Or.inr (actual_weld_outer_one_le.trans H)),mul_zero]

private theorem cap_radial_mass_recover (v : Bool×Bool) :
    (concreteCapQuietArea v).real univ =
      2*Real.pi*(∫ r in (0:ℝ)..4,capRadiusProfile r) := by
  rw [Measure.real,concreteCapQuietArea,
    Measure.map_apply (actual_cap_cartesian_to_screen_continuous v).measurable MeasurableSet.univ,
    preimage_univ]
  change capAreaCartesian.real univ = _
  have Q := actual_quiet_cartesian_cap_radial_integral (fun _=>1)
  simpa only [mul_one,integral_const,smul_eq_mul] using Q

private theorem same_annular_radial_integral (v : Bool×Bool) :
    (∫ p, concreteAnnularCoreReadout v p ∂actualFourCoreQuietArea) =
      2*Real.pi*(∫ r in (0:ℝ)..4,capRadiusProfile r*annularCutoff ((concreteWeldRadius r)^2)) := by
  let g := concreteAnnularCoreReadout v
  have C : Continuous g := actual_annular_core_readout_continuous v
  have I : (actualQuietCapPatch v).indicator g = g := by
    funext p
    by_cases h : p∈actualQuietCapPatch v
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      exact (actual_annular_core_readout_dark_outside v p h).symm
  have R : (∫ p,g p ∂actualFourCoreQuietArea) =
      ∫ p,g p ∂(actualFourCoreQuietArea.restrict (actualQuietCapPatch v)) := by
    have X := integral_indicator (μ:=actualFourCoreQuietArea) (f:=g)
      (actual_quiet_cap_patch_measurable v)
    rw [I] at X
    exact X
  have Map : (∫ p,g p ∂concreteCapQuietArea v) =
      ∫ z,g (capCartesianToScreen v z) ∂capAreaCartesian := by
    unfold concreteCapQuietArea
    exact integral_map_of_stronglyMeasurable (μ:=capAreaCartesian) (f:=g)
      (actual_cap_cartesian_to_screen_continuous v).measurable C.measurable.stronglyMeasurable
  have E : (∫ z,g (capCartesianToScreen v z) ∂capAreaCartesian) =
    ∫ z,annularCutoff ((concreteWeldRadius (cornerRad z))^2) ∂capAreaCartesian := by
    apply integral_congr_ae
    have Z : ∀ᵐ z ∂capAreaCartesian, z∈capAreaDisk :=
      (withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem (μ:=volume) actual_cap_area_disk_measurable)
    filter_upwards [Z] with z hz
    have K := actual_cap_chart_old_distance v (clampCap z)
    rw [actual_clamp_cap_is_exact z hz] at K
    exact congrArg annularCutoff K
  change (∫ p,g p ∂actualFourCoreQuietArea)=_
  calc
    _ = ∫ p,g p ∂(actualFourCoreQuietArea.restrict (actualQuietCapPatch v)) := R
    _ = ∫ p,g p ∂concreteCapQuietArea v := by rw [actual_total_quiet_area_restrict_to_registered_cap]
    _ = ∫ z,g (capCartesianToScreen v z) ∂capAreaCartesian := Map
    _ = ∫ z,annularCutoff ((concreteWeldRadius (cornerRad z))^2) ∂capAreaCartesian := E
    _ = _ := actual_quiet_cartesian_cap_radial_integral
      (fun r : ℝ=>annularCutoff ((concreteWeldRadius r)^2))

private theorem lift_weight_integral (v : Bool×Bool) :
    Real.pi*(∫ s in (0:ℝ)..(concreteWeldRadius 4)^2, actualPillowCapWeightSq s) =
      2*(concreteCapQuietArea v).real univ := by
  have Q := actual_pillow_cap_radial_area_doubling (fun _=>1) continuous_const 4 (by norm_num)
  rw [actual_weld_radius_four_readback] at Q
  simp only [mul_one] at Q
  rw [Q,cap_radial_mass_recover v]
  ring

private theorem lift_annular_integral (v : Bool×Bool) :
    Real.pi*(∫ s in (0:ℝ)..(concreteWeldRadius 4)^2, actualPillowAnnularWeighted s) =
      2*(∫ p,concreteAnnularCoreReadout v p ∂actualFourCoreQuietArea) := by
  have J : Continuous (fun r=>annularCutoff ((concreteWeldRadius r)^2)) :=
    actual_annular_cutoff_contDiff.continuous.comp (concreteWeldRadius_smooth.continuous.pow 2)
  have Q := actual_pillow_cap_radial_area_doubling _ J 4 (by norm_num)
  rw [actual_weld_radius_four_readback] at Q
  change (∫ s in (0:ℝ)..(concreteWeldRadius 4)^2,actualPillowAnnularWeighted s) = _ at Q
  rw [Q,same_annular_radial_integral v]
  ring

def actualPillowTorusQuietWeight (z : UnitAddTorus (Fin 2)) : ℝ :=
  1 + ∑ v : Bool×Bool,pillowProfileTorus actualPillowWeightCorrection v z

def actualPillowTorusAnnularShape (v : Bool×Bool) (z : UnitAddTorus (Fin 2)) : ℝ :=
  pillowProfileTorus actualPillowAnnularWeighted v z

private theorem weight_correction_continuous : Continuous actualPillowWeightCorrection :=
  actual_pillow_cap_weight_smooth.continuous.sub continuous_const

private theorem weighted_shape_continuous : Continuous actualPillowAnnularWeighted :=
  actual_pillow_cap_weight_smooth.continuous.mul
    (actual_annular_cutoff_contDiff.continuous.comp actual_pillow_old_dist_smooth.continuous)

private theorem torus_weight_correction_integrable (v : Bool×Bool) :
    Integrable (pillowProfileTorus actualPillowWeightCorrection v) volume :=
  (pillow_profile_torus_continuous _ weight_correction_continuous _).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private theorem torus_weight_integrable : Integrable actualPillowTorusQuietWeight volume := by
  let Q := UnitAddTorus (Fin 2)
  let K := fun z : Q=>∑ v : Bool×Bool,pillowProfileTorus actualPillowWeightCorrection v z
  have C : Integrable (fun _ : Q=>(1:ℝ)) volume := integrable_const 1
  have S : Integrable K volume :=
    integrable_finsetSum (μ:=volume) Finset.univ (f:=pillowProfileTorus actualPillowWeightCorrection)
      (fun v _=>torus_weight_correction_integrable v)
  exact C.add S

private theorem torus_shape_integrable (v : Bool×Bool) :
    Integrable (actualPillowTorusAnnularShape v) volume :=
  (pillow_profile_torus_continuous _ weighted_shape_continuous _).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem actual_pillow_torus_annular_shape_same_area (v : Bool×Bool) :
    (∫ z, actualPillowTorusAnnularShape v z) =
      (2/1024:ℝ)*(∫ p,concreteAnnularCoreReadout v p ∂actualFourCoreQuietArea) := by
  unfold actualPillowTorusAnnularShape
  rw [actual_pillow_torus_radial_profile_mean _ weighted_shape_continuous _
    (concreteWeldRadius 4) actual_weld_lift_radius_bounds.1 actual_weld_lift_radius_bounds.2
    actual_weld_annular_weighted_cutoff]
  rw [div_mul_eq_mul_div,lift_annular_integral,div_mul_eq_mul_div]

private theorem actual_pillow_torus_weight_correction_same_area (v : Bool×Bool) :
    (∫ z,pillowProfileTorus actualPillowWeightCorrection v z) =
      (2*(concreteCapQuietArea v).real univ -
        Real.pi*(concreteWeldRadius 4)^2)/1024 := by
  rw [actual_pillow_torus_radial_profile_mean _ weight_correction_continuous _
    (concreteWeldRadius 4) actual_weld_lift_radius_bounds.1 actual_weld_lift_radius_bounds.2
    actual_weld_weight_correction_cutoff]
  unfold actualPillowWeightCorrection
  rw [intervalIntegral.integral_sub
    (actual_pillow_cap_weight_smooth.continuous.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul,mul_one]
  rw [div_mul_eq_mul_div,mul_sub,lift_weight_integral v]

private theorem actual_quiet_area_sum_by_pieces :
    quietArea actualFourCoreQuietArea =
      (∑ v : Bool×Bool,(concreteCapQuietArea v).real univ) +
      (∑ s : Bool,(concreteFlatQuietArea s).real univ) := by
  unfold quietArea
  rw [actualFourCoreQuietArea,add_apply,Measure.sum_apply _ MeasurableSet.univ,
    Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,tsum_fintype,
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr (fun v _=>(actual_concrete_cap_area_finite v).ne))
      (ENNReal.sum_ne_top.mpr (fun s _=>(actual_concrete_flat_area_finite s).ne)),
    ENNReal.toReal_sum (fun v _=>(actual_concrete_cap_area_finite v).ne),
    ENNReal.toReal_sum (fun s _=>(actual_concrete_flat_area_finite s).ne)]
  rfl

private theorem flat_piece_mass (s : Bool) :
    (concreteFlatQuietArea s).real univ=256-Real.pi*(concreteWeldRadius 4)^2 := by
  simp only [Measure.real,concreteFlatQuietArea,
    Measure.map_apply (actual_concrete_flat_sheet_continuous s).measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact SheetArea.original_flat_exterior_sheet_area s

theorem actual_pillow_torus_quiet_weight_same_area :
    (∫ z,actualPillowTorusQuietWeight z) = (2/1024:ℝ)*quietArea actualFourCoreQuietArea := by
  unfold actualPillowTorusQuietWeight
  rw [integral_add (integrable_const _)
    (integrable_finsetSum _ (fun v _=>torus_weight_correction_integrable v)),
    integral_const,probReal_univ,one_smul,
    integral_finsetSum _ (fun v _=>torus_weight_correction_integrable v)]
  simp_rw [actual_pillow_torus_weight_correction_same_area]
  rw [actual_quiet_area_sum_by_pieces]
  simp_rw [flat_piece_mass]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

def actualPillowTorusAnnularRHS (F : ℝ) (v : Bool×Bool) (u : ℝ)
    (z : UnitAddTorus (Fin 2)) : ℝ :=
  -((uniformPulseReadout F ⟨u,0,0,0⟩ /
      quietMean actualFourCoreQuietArea (concreteAnnularCoreReadout v)) *
        actualPillowTorusAnnularShape v z -
    quietMean actualFourCoreQuietArea (concreteAnnularPulse F v u)*actualPillowTorusQuietWeight z)/F

theorem actual_pillow_torus_annular_rhs_wrap (F : ℝ) (v : Bool×Bool) (u : ℝ) (x : Plane) :
    actualPillowTorusAnnularRHS F v u (wrap x)=actualPillowLiftedAnnularRHS F v u (x 0,x 1) := by
  unfold actualPillowTorusAnnularRHS actualPillowLiftedAnnularRHS
    actualPillowTorusAnnularShape actualPillowGlobalAnnularShape
    actualPillowTorusQuietWeight actualPillowGlobalWeight
  simp only [pillow_profile_torus_wrap,pillowProfilePlane]

/-- The normalization cancels only because the torus source uses the same
actual quiet Cartesian cap and flat exterior area as the physical mean. -/
theorem actual_pillow_torus_annular_rhs_zero_mean (F : ℝ) (v : Bool×Bool) (u : ℝ) :
    (∫ z,actualPillowTorusAnnularRHS F v u z)=0 := by
  let a := uniformPulseReadout F ⟨u,0,0,0⟩ /
    quietMean actualFourCoreQuietArea (concreteAnnularCoreReadout v)
  let m := quietMean actualFourCoreQuietArea (concreteAnnularPulse F v u)
  have Q : m * quietArea actualFourCoreQuietArea =
      a*(∫ p,concreteAnnularCoreReadout v p ∂actualFourCoreQuietArea) := by
    unfold m quietMean
    rw [div_mul_cancel₀ _ actual_four_core_quiet_area_positive.ne']
    change (∫ p,a*concreteAnnularCoreReadout v p ∂actualFourCoreQuietArea)=_
    rw [integral_const_mul]
  change (∫ z,-(a*actualPillowTorusAnnularShape v z-m*actualPillowTorusQuietWeight z)/F)=0
  rw [integral_div,integral_neg,integral_sub ((torus_shape_integrable v).const_mul a)
    (torus_weight_integrable.const_mul m),integral_const_mul,integral_const_mul,
    actual_pillow_torus_annular_shape_same_area,actual_pillow_torus_quiet_weight_same_area]
  have C : a*((2/1024:ℝ)*(∫ p, concreteAnnularCoreReadout v p ∂actualFourCoreQuietArea)) =
      m*((2/1024:ℝ)*quietArea actualFourCoreQuietArea) := by
    linear_combination -(2/1024:ℝ)*Q
  rw [C,sub_self,neg_zero,zero_div]

#print axioms actual_pillow_torus_annular_shape_same_area
#print axioms actual_pillow_torus_quiet_weight_same_area
#print axioms actual_pillow_torus_annular_rhs_wrap
#print axioms actual_pillow_torus_annular_rhs_zero_mean

end
end SAQG.Full.Gravity.ProductScreen
