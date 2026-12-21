import Gravity.Section27AngularSquareArea
import Gravity.Section27QuietAreaCap

/-! Source-exact arbitrary angular cap measure for the concrete §27
pillowcase branch. Compose the scaled square with the actual isothermal
inverse, and then the actual cut chart into the same quotient screen.
Every integrable (not necessarily radial) scalar test has total branch
pullback integral exactly twice its integral against the actual cap dA.
No global torus map, compact Poisson existence or H descent is asserted. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000
open Set Topology MeasureTheory
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen

local instance angularCapTargetMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance angularCapTargetBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

def actualNativePillowCapPoint (q : ℝ×ℝ) : ℝ×ℝ :=
  actualIsoCapInverse (actualPillowScaledSquare q)

def actualRegisteredPillowCapPoint (v : Bool×Bool) (q : ℝ×ℝ) : FourCoreScreen :=
  capCartesianToScreen v (actualNativePillowCapPoint q)

theorem actual_native_pillow_cap_radius (q : ℝ×ℝ) :
    cornerRad (actualNativePillowCapPoint q)=actualPillowRadius (cornerNormSq q) := by
  rw [actualNativePillowCapPoint,actual_iso_cap_inverse_radius,actualIsoBackRadius,
    actual_scaled_square_radius,mul_div_cancel_left₀ _ isoWeldScale_pos.ne']

theorem actual_pillow_cap_branch_native_on_disc (q : ℝ×ℝ) (hq : q∈ActualPillowCapDisk) :
    actualNativePillowCapPoint q∈capAreaDisk := by
  have hr : cornerRad (actualNativePillowCapPoint q)≤4 := by
    rw [actual_native_pillow_cap_radius]
    apply actual_cap_isothermal_radius_increasing.le_iff_le.mp
    rw [actual_pillow_radius_readback,mul_comm]
    exact (le_div_iff₀ isoWeldScale_pos).mp hq
  exact ((Real.sqrt_le_iff).mp hr).2

theorem actual_pillow_cap_branch_readback_complex_square (z : ℂ) :
    isothermalCapChart (actualNativePillowCapPoint (branchPair z))=
      cornerScale isoWeldScale (branchPair (pillowSquare z)) := by
  rw [actualNativePillowCapPoint,actual_iso_cap_inverse_right,actualPillowScaledSquare,
    actual_complex_square_is_old_corner_square]

theorem actual_registered_angular_branch_matches_old_weld (q : ℝ×ℝ)
    (h : 3≤cornerRad (actualNativePillowCapPoint q)) :
    actual_cap_disk_weld (actualNativePillowCapPoint q)=unfoldedCornerSquare q := by
  have E := actual_cap_isothermal_chart_weld (actualNativePillowCapPoint q) h
  rw [actualNativePillowCapPoint,actual_iso_cap_inverse_right,actualPillowScaledSquare] at E
  have hScale : Function.Injective (cornerScale isoWeldScale) := by
    intro x y W
    exact Prod.ext (mul_left_cancel₀ isoWeldScale_pos.ne' (congrArg Prod.fst W))
      (mul_left_cancel₀ isoWeldScale_pos.ne' (congrArg Prod.snd W))
  exact hScale E.symm

theorem actual_native_pillow_cap_point_measurable : Measurable actualNativePillowCapPoint :=
  actual_iso_cap_inverse_measurable.comp actual_scaled_square_measurable

theorem actual_registered_pillow_cap_measurable (v : Bool×Bool) :
    Measurable (actualRegisteredPillowCapPoint v) :=
  (actual_cap_cartesian_to_screen_continuous v).measurable.comp
    actual_native_pillow_cap_point_measurable

theorem actual_iso_inverse_area_transports_back :
    Measure.map actualIsoCapInverse actualIsoCapArea=capAreaCartesian := by
  rw [←actual_native_cap_isothermal_area_transport,Measure.map_map actual_iso_cap_inverse_measurable
    actual_cap_isothermal_chart_smooth.continuous.measurable]
  have h : actualIsoCapInverse ∘ isothermalCapChart=id := funext actual_iso_cap_inverse_left
  rw [h,Measure.map_id]

theorem actual_native_pillow_cap_area_doubles :
    Measure.map actualNativePillowCapPoint actualPillowLiftCapArea=
      (2:ℝ≥0∞) • capAreaCartesian := by
  change Measure.map (actualIsoCapInverse ∘ actualPillowScaledSquare) actualPillowLiftCapArea=_
  rw [←Measure.map_map actual_iso_cap_inverse_measurable actual_scaled_square_measurable,
    actual_pillow_scaled_square_doubles_iso_area,
    Measure.map_smul _ actual_iso_cap_inverse_measurable.aemeasurable,
    actual_iso_inverse_area_transports_back]

theorem actual_total_quiet_area_restrict_to_registered_cap (v : Bool×Bool) :
    actualFourCoreQuietArea.restrict (actualQuietCapPatch v)=concreteCapQuietArea v := by
  ext B hB
  rw [Measure.restrict_apply hB,actual_quiet_area_exact_over_cap v
    (hB.inter (actual_quiet_cap_patch_measurable v)) inter_subset_right]
  unfold concreteCapQuietArea
  have hM := (actual_cap_cartesian_to_screen_continuous v).measurable
  rw [Measure.map_apply hM (hB.inter (actual_quiet_cap_patch_measurable v)),Measure.map_apply hM hB]
  congr 1
  ext z
  constructor
  · exact And.left
  · exact fun h=>⟨h,actual_cartesian_cap_lands_in_its_patch v z⟩

theorem original_actual_angular_pillow_cap_measure_doubles (v : Bool×Bool) :
    Measure.map (actualRegisteredPillowCapPoint v) actualPillowLiftCapArea =
      (2:ℝ≥0∞) • (actualFourCoreQuietArea.restrict (actualQuietCapPatch v)) := by
  change Measure.map (capCartesianToScreen v ∘ actualNativePillowCapPoint) actualPillowLiftCapArea=_
  have hf := (actual_cap_cartesian_to_screen_continuous v).measurable
  rw [←Measure.map_map hf actual_native_pillow_cap_point_measurable,
    actual_native_pillow_cap_area_doubles,Measure.map_smul _ hf.aemeasurable,
    actual_total_quiet_area_restrict_to_registered_cap]
  rfl

theorem original_actual_angular_pillow_cap_integral_doubles (v : Bool×Bool)
    (f : FourCoreScreen→ℝ)
    (hf : Integrable f (actualFourCoreQuietArea.restrict (actualQuietCapPatch v))) :
    Integrable (f ∘ actualRegisteredPillowCapPoint v) actualPillowLiftCapArea ∧
      (∫ q,f (actualRegisteredPillowCapPoint v q) ∂actualPillowLiftCapArea)=
        2*(∫ p in actualQuietCapPatch v,f p ∂actualFourCoreQuietArea) := by
  have hm :
      Integrable f (Measure.map (actualRegisteredPillowCapPoint v) actualPillowLiftCapArea) := by
    rw [original_actual_angular_pillow_cap_measure_doubles]
    exact hf.smul_measure (by norm_num)
  have hMeas := (actual_registered_pillow_cap_measurable v).aemeasurable
    (μ:=actualPillowLiftCapArea)
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hMeas).mp hm,?_⟩
  rw [←integral_map hMeas hm.aestronglyMeasurable,
    original_actual_angular_pillow_cap_measure_doubles,integral_smul_measure]
  norm_num [smul_eq_mul]

#print axioms actual_native_pillow_cap_radius
#print axioms actual_pillow_cap_branch_native_on_disc
#print axioms actual_pillow_cap_branch_readback_complex_square
#print axioms actual_registered_angular_branch_matches_old_weld
#print axioms actual_native_pillow_cap_area_doubles
#print axioms actual_total_quiet_area_restrict_to_registered_cap
#print axioms original_actual_angular_pillow_cap_measure_doubles
#print axioms original_actual_angular_pillow_cap_integral_doubles
end SAQG.Full.Gravity.ProductScreen
