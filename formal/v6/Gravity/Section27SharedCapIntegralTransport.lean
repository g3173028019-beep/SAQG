import Gravity.Section27QuietAreaCap

/-! Literal source quotient measure change of coordinates on a Borel
part of one prepared cap. The clamping map is used only on the support
where it is the true Cartesian chart inverse. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen.NativeBoxCap

local instance nativeBoxCapTransportMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance nativeBoxCapTransportBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

def actualCapRegion (v : Bool×Bool) (B : Set (ℝ×ℝ)) : Set FourCoreScreen :=
  Subtype.val '' {p : ResolvedCornerPatch v.1 v.2 |
    (actual_four_core_screen_chart v.1 v.2 p).val ∈ B}

theorem actual_cap_region_measurable
    (v : Bool×Bool) {B : Set (ℝ×ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (actualCapRegion v B) := by
  have hmap : Measurable (fun p : ResolvedCornerPatch v.1 v.2=>
      (actual_four_core_screen_chart v.1 v.2 p).val) :=
    (continuous_subtypeVal.comp (actual_four_core_screen_chart v.1 v.2).continuous).measurable
  exact (MeasurableEmbedding.subtypeVal (actual_quiet_cap_patch_measurable v)).measurableSet_image.mpr
    (hmap hB)

theorem actual_cap_region_lies_in_cap (v : Bool×Bool) (B : Set (ℝ×ℝ)) :
    actualCapRegion v B ⊆ actualQuietCapPatch v := by
  rintro _ ⟨p,_,rfl⟩
  exact p.property

theorem actual_cap_region_coords (v : Bool×Bool) (B : Set (ℝ×ℝ))
    (p : ResolvedCornerPatch v.1 v.2) :
    p.val∈actualCapRegion v B ↔ (actual_four_core_screen_chart v.1 v.2 p).val∈B := by
  constructor
  · rintro ⟨q,hq,he⟩
    have hqp : q=p := Subtype.ext he
    subst q
    exact hq
  · exact fun h => ⟨p,h,rfl⟩

theorem actual_cap_region_preimage_on_disk
    (v : Bool×Bool) (B : Set (ℝ×ℝ)) (z : ℝ×ℝ) (hz : z∈capAreaDisk) :
    capCartesianToScreen v z∈actualCapRegion v B ↔ z∈B := by
  unfold capCartesianToScreen
  rw [actual_cap_region_coords,
    (actual_four_core_screen_chart v.1 v.2).apply_symm_apply,
    actual_clamp_cap_is_exact z hz]

theorem actual_quiet_cap_restrict_cartesian_pushforward
    (v : Bool×Bool) {B : Set (ℝ×ℝ)} (hB : MeasurableSet B) :
    actualFourCoreQuietArea.restrict (actualCapRegion v B)=
      (capAreaCartesian.restrict B).map (capCartesianToScreen v) := by
  have hR := actual_cap_region_measurable v hB
  have hto := (actual_cap_cartesian_to_screen_continuous v).measurable
  have hsub : actualCapRegion v B⊆actualQuietCapPatch v := actual_cap_region_lies_in_cap v B
  have hμ : actualFourCoreQuietArea.restrict (actualCapRegion v B)=
      (concreteCapQuietArea v).restrict (actualCapRegion v B) := by
    ext1 U hU
    rw [Measure.restrict_apply hU,Measure.restrict_apply hU]
    exact actual_quiet_area_exact_over_cap v (hU.inter hR) (inter_subset_right.trans hsub)
  rw [hμ,concreteCapQuietArea,Measure.restrict_map hto hR]
  congr 1
  have hpre : MeasurableSet (capCartesianToScreen v ⁻¹' actualCapRegion v B) := hto hR
  have hEq : (capCartesianToScreen v ⁻¹' actualCapRegion v B)∩capAreaDisk=B∩capAreaDisk := by
    ext z
    constructor
    · rintro ⟨h,hz⟩
      exact ⟨(actual_cap_region_preimage_on_disk v B z hz).mp h,hz⟩
    · rintro ⟨h,hz⟩
      exact ⟨(actual_cap_region_preimage_on_disk v B z hz).mpr h,hz⟩
  rw [capAreaCartesian,restrict_withDensity hpre,restrict_withDensity hB,
    Measure.restrict_restrict hpre,Measure.restrict_restrict hB,hEq]

theorem actual_quiet_cap_integral_transport
    (v : Bool×Bool) {B : Set (ℝ×ℝ)} (hB : MeasurableSet B)
    (H : FourCoreScreen→ℝ) (hH : Measurable H) :
    (∫ p in actualCapRegion v B,H p ∂actualFourCoreQuietArea)=
      (∫ z in B,H (capCartesianToScreen v z) ∂capAreaCartesian) := by
  rw [actual_quiet_cap_restrict_cartesian_pushforward v hB,
    integral_map_of_stronglyMeasurable
      (actual_cap_cartesian_to_screen_continuous v).measurable hH.stronglyMeasurable]

#print axioms actual_cap_region_measurable
#print axioms actual_cap_region_preimage_on_disk
#print axioms actual_quiet_cap_restrict_cartesian_pushforward
#print axioms actual_quiet_cap_integral_transport

end SAQG.Full.Gravity.ProductScreen.NativeBoxCap
