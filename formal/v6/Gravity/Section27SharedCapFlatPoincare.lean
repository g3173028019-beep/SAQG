import Gravity.Section27SharedNativeBoxRegions
import Gravity.Section27QuietFlatPoincare

/-! Actual shared branch dispatch, original cap and strict flat exterior.
Re-derived after reset, using the same measured variances and native
fields as the previously checked result. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen.NativeBoxLocal
open CoverPoincare LocalPoincare

local instance sharedCapFlatMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance sharedCapFlatBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

theorem original_actual_shared_cap_box_poincare {p : FourCoreScreen}
    (W : ActualNativeBoxAt p) (v : Bool×Bool) (hW : W.native=originalCapOpenData v) :
    ∃ K≥0,∀ u : actualSmoothHeightL2Core,∃ m : ℝ,
      varianceAbout actualFourCoreQuietArea W.testRegion (actualSmoothRepresentative u) m≤
        K*(∫ x in W.energyRegion,actualSinglePatchQuadratic W.tracePatch u x ∂actualFourCoreQuietArea) := by
  let z := W.native.coord p
  let r := W.radius
  let a := z.1-2*r
  let b := z.1+2*r
  let c := z.2-2*r
  let d := z.2+2*r
  have hr : 0<2*r := mul_pos (by norm_num) W.radiusPos
  have hab : a<b := (sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr)
  have hcd : c<d := (sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr)
  have hj : W.native.chart=.cap v := congrArg ActualNativeOpenData.chart hW
  have hsub : rectDomain a b c d⊆capAreaDisk := by
    have h := actual_energy_parameter_box_native W
    rw [hj] at h
    exact h.trans (actual_strict_cap_subset_closed_disk v)
  refine ⟨4*max ((b-a)^2) ((d-c)^2),by positivity,?_⟩
  intro u
  let H := actualSmoothRepresentative u
  obtain ⟨f,X,Y,_,hX,hY,hEq,hD⟩ := actual_box_derivative_extensions W u
  have hDx (x) (hx : x∈Icc a b) (y) (hy : y∈Icc c d) :
      HasDerivAt (fun s=>NativeBoxCap.actualCapPull v H (s,y)) (X (x,y)) x := by
    have h := (hD (x,y) ⟨hx,hy⟩).2.2.1
    rw [hj] at h
    exact h
  have hDy (x) (hx : x∈Icc a b) (y) (hy : y∈Icc c d) :
      HasDerivAt (fun s=>NativeBoxCap.actualCapPull v H (x,s)) (Y (x,y)) y := by
    have h := (hD (x,y) ⟨hx,hy⟩).2.2.2
    rw [hj] at h
    exact h
  have h := NativeBoxCap.original_quiet_cap_region_poincare v hab hcd hsub H H.continuous
    X Y hX hY hDx hDy
  let m := rectangleMean a b c d (NativeBoxCap.actualCapPull v H)
  have hR : W.energyRegion=NativeBoxCap.actualCapRegion v (rectDomain a b c d) :=
    actual_registered_cap_energy_region W v hW
  have hQ :
      (∫ x in W.energyRegion,NativeBoxCap.actualCapRegionEnergy v X Y x ∂actualFourCoreQuietArea)=
        ∫ x in W.energyRegion,actualSinglePatchQuadratic W.tracePatch u x ∂actualFourCoreQuietArea := by
    apply setIntegral_congr_fun (actual_native_box_energy_measurable W)
    intro x hx
    have hR₀ : x∈(originalCapOpenData v).region := by
      have ht : x∈W.native.region := hx.1
      rwa [hW] at ht
    have hp : x∈actualQuietCapPatch v :=
      (show actual_corner_dist_sq 8 8 v.1 v.2 x<resolvedCutoffSquare from hR₀).le
    have hz : W.native.coord x=((actual_four_core_screen_chart v.1 v.2) ⟨x,hp⟩).val := by
      rw [hW]
      exact actual_cap_native_coordinate_of_mem v x hp
    have he := actual_single_box_quadratic_with_native_extensions W u X Y
      (fun q hq => (hEq q hq).2) hx
    dsimp only at he
    rw [hj] at he
    have heQ := actual_trace_cap_quadratic v (W.native.coord x)
      (X (W.native.coord x),Y (W.native.coord x))
    dsimp only at heQ
    rw [heQ,hz] at he
    unfold NativeBoxCap.actualCapRegionEnergy
    rw [dite_eq_left hp]
    exact he
  refine ⟨m,(actual_native_box_variance_patch_le_energy W u m).trans ?_⟩
  rw [←hQ,hR]
  exact h

theorem original_actual_shared_flat_box_poincare {p : FourCoreScreen}
    (W : ActualNativeBoxAt p) (s : Bool) (hW : W.native=originalFlatOpenData s) :
    ∃ K≥0,∀ u : actualSmoothHeightL2Core,∃ m : ℝ,
      varianceAbout actualFourCoreQuietArea W.testRegion (actualSmoothRepresentative u) m≤
        K*(∫ x in W.energyRegion,actualSinglePatchQuadratic W.tracePatch u x ∂actualFourCoreQuietArea) := by
  let z := W.native.coord p
  let r := W.radius
  let a := z.1-2*r
  let b := z.1+2*r
  let c := z.2-2*r
  let d := z.2+2*r
  have hr : 0<2*r := mul_pos (by norm_num) W.radiusPos
  have hab : a<b := (sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr)
  have hcd : c<d := (sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr)
  have hj : W.native.chart=.flat s := congrArg ActualNativeOpenData.chart hW
  have hsub : rectDomain a b c d⊆flatAreaExterior s∩strictFlatBox := by
    have hb : rectDomain a b c d⊆actualScalarChartDomain (.flat s) := by
      have h := actual_energy_parameter_box_native W
      rwa [hj] at h
    intro x hx
    have h := hb hx
    have hExt : concreteFlatSheet s x∈EdgeChart.quietExterior := h.2
    refine ⟨⟨⟨⟨h.1.1.1.le,h.1.1.2.le⟩,⟨h.1.2.1.le,h.1.2.2.le⟩⟩,
      mem_iInter.mpr ?_⟩,h.1⟩
    intro v
    exact mem_iInter.mp hExt v
  refine ⟨2*max ((b-a)^2) ((d-c)^2),by positivity,?_⟩
  intro u
  let H := actualSmoothRepresentative u
  obtain ⟨f,X,Y,_,hX,hY,hEq,hD⟩ := actual_box_derivative_extensions W u
  have hDx (x) (hx : x∈Icc a b) (y) (hy : y∈Icc c d) :
      HasDerivAt (fun q=>actualFlatPull s H (q,y)) (X (x,y)) x := by
    have h := (hD (x,y) ⟨hx,hy⟩).2.2.1
    rw [hj] at h
    exact h
  have hDy (x) (hx : x∈Icc a b) (y) (hy : y∈Icc c d) :
      HasDerivAt (fun q=>actualFlatPull s H (x,q)) (Y (x,y)) y := by
    have h := (hD (x,y) ⟨hx,hy⟩).2.2.2
    rw [hj] at h
    exact h
  have h := original_quiet_flat_region_poincare s hab hcd hsub H H.continuous
    X Y hX hY hDx hDy
  let m := rectangleMean a b c d (actualFlatPull s H)
  have hR : W.energyRegion=actualFlatRegion s (rectDomain a b c d) :=
    actual_registered_flat_energy_region W s hW
  have hQ :
      (∫ x in W.energyRegion,actualFlatRegionEnergy X Y x ∂actualFourCoreQuietArea)=
        ∫ x in W.energyRegion,actualSinglePatchQuadratic W.tracePatch u x ∂actualFourCoreQuietArea := by
    apply setIntegral_congr_fun (actual_native_box_energy_measurable W)
    intro x hx
    have he := actual_single_box_quadratic_with_native_extensions W u X Y
      (fun q hq => (hEq q hq).2) hx
    have hz : W.native.coord x=actualFlatCoords x := by rw [hW]; rfl
    dsimp only at he
    rw [hj,hz] at he
    rw [actual_flat_area_energy_cartesian,←he]
    unfold actualNativeInverseTriple dirichletQuad
    ring
  refine ⟨m,(actual_native_box_variance_patch_le_energy W u m).trans ?_⟩
  rw [←hQ,hR]
  exact h

#print axioms original_actual_shared_cap_box_poincare
#print axioms original_actual_shared_flat_box_poincare
end SAQG.Full.Gravity.ProductScreen.NativeBoxLocal
