import Gravity.Section27ConcreteCoreReadout

/-! The actual cutoff circle has zero quiet area on the genuine
rounded quotient. It is not removed from the point topology.
The cap chart preimage of the weld is its Euclidean radius-four
circle, and the actual exterior measures already exclude it. -/

noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen

local instance weldBoundaryBorelMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance weldBoundaryBorelSpace : BorelSpace FourCoreScreen := ⟨rfl⟩

theorem actual_planar_circle_level_volume_zero (R : ℝ) :
    (volume : Measure (ℝ×ℝ)) {z | cornerNormSq z=R} = 0 := by
  let C : Set (ℝ×ℝ) := {z | cornerNormSq z=R}
  have hC : MeasurableSet C := by
    have h : Continuous cornerNormSq := by unfold cornerNormSq; fun_prop
    exact (isClosed_eq h continuous_const).measurableSet
  change ((volume : Measure ℝ).prod volume) C=0
  rw [Measure.prod_apply hC]
  have hzero : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' C)=0 := by
    intro x
    let t := Real.sqrt (R-x^2)
    have hsub : Prod.mk x ⁻¹' C ⊆ ({t} ∪ {-t} : Set ℝ) := by
      intro y hy
      have hys : y^2=R-x^2 := by
        change x^2+y^2=R at hy
        linarith
      have hyabs : |y|=t := by
        dsimp [t]
        rw [←hys,Real.sqrt_sq_eq_abs]
      by_cases h : 0≤y
      · exact Or.inl (mem_singleton_iff.mpr (by simpa only [abs_of_nonneg h] using hyabs))
      · refine Or.inr (mem_singleton_iff.mpr ?_)
        rw [abs_of_neg (lt_of_not_ge h)] at hyabs
        linarith
    exact le_antisymm ((measure_mono hsub).trans_eq
      (measure_union_null (measure_singleton _) (measure_singleton _))) bot_le
  simp only [hzero,lintegral_zero]

def actualWeldBoundary (v : Bool×Bool) : Set FourCoreScreen :=
  {p | actual_corner_dist_sq 8 8 v.1 v.2 p=resolvedCutoffSquare}

theorem actual_weld_boundary_measurable (v : Bool×Bool) : MeasurableSet (actualWeldBoundary v) :=
  (isClosed_eq (actual_corner_dist_sq_continuous 8 8 v.1 v.2)
    continuous_const).measurableSet

theorem actual_cartesian_weld_preimage_on_disk (v : Bool×Bool) (z : ℝ×ℝ)
    (hd : z∈capAreaDisk) :
    capCartesianToScreen v z∈actualWeldBoundary v ↔ cornerNormSq z=(4:ℝ)^2 := by
  have hr := actual_cap_chart_old_distance v (clampCap z)
  change (actual_corner_dist_sq 8 8 v.1 v.2 (capCartesianToScreen v z)=resolvedCutoffSquare) ↔ _
  unfold capCartesianToScreen
  rw [hr,actual_clamp_cap_is_exact z hd]
  unfold resolvedCutoffSquare
  have hσ (r : ℝ) (h : 0≤r) : 0≤concreteWeldRadius r := by
    have hmono := concreteWeldRadius_increasing.monotone h
    rwa [concreteWeldRadius_interior 0 (by norm_num)] at hmono
  have hn : 0≤cornerRad z := Real.sqrt_nonneg _
  rw [sq_eq_sq₀ (hσ (cornerRad z) hn) (hσ 4 (by norm_num))]
  constructor
  · intro h
    have hr4 := concreteWeldRadius_increasing.injective h
    rw [←hr4,cornerRad,Real.sq_sqrt (show 0≤cornerNormSq z from add_nonneg (sq_nonneg _) (sq_nonneg _))]
  · intro h
    rw [cornerRad,h,Real.sqrt_sq (show (0:ℝ)≤4 by norm_num)]

theorem actual_weld_boundary_quiet_area_zero (v : Bool×Bool) :
    actualFourCoreQuietArea (actualWeldBoundary v)=0 := by
  have hM := actual_weld_boundary_measurable v
  have hC : actualWeldBoundary v⊆actualQuietCapPatch v := fun _ h=>Eq.le h
  rw [actual_quiet_area_exact_over_cap v hM hC,concreteCapQuietArea,
    Measure.map_apply (actual_cap_cartesian_to_screen_continuous v).measurable hM]
  let B := capCartesianToScreen v ⁻¹' actualWeldBoundary v
  change capAreaCartesian B=0
  have hS := actual_cartesian_cap_area_sandwich.2 B
  have hB : MeasurableSet B := (actual_cap_cartesian_to_screen_continuous v).measurable hM
  rw [Measure.restrict_apply hB] at hS
  have hsub : (B∩capAreaDisk) ⊆ {z | cornerNormSq z=(4:ℝ)^2} :=
    fun z ⟨hz,hd⟩=>(actual_cartesian_weld_preimage_on_disk v z hd).1 hz
  exact le_antisymm (hS.trans ((measure_mono hsub).trans_eq
    (actual_planar_circle_level_volume_zero ((4:ℝ)^2)))) bot_le

theorem original_four_circular_welds_quiet_null :
    actualFourCoreQuietArea (⋃ v : Bool×Bool, actualWeldBoundary v)=0 := by
  exact measure_iUnion_null (fun v=>actual_weld_boundary_quiet_area_zero v)

#print axioms actual_planar_circle_level_volume_zero
#print axioms actual_cartesian_weld_preimage_on_disk
#print axioms actual_weld_boundary_quiet_area_zero
#print axioms original_four_circular_welds_quiet_null
end SAQG.Full.Gravity.ProductScreen
