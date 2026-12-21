import Gravity.Section27SharedNativeBoxLocal
import Gravity.Section27ActualNativeAtlasInstance
import Gravity.Section27SharedCapTransportPoincare
import Gravity.Section27WeldQuietArea

/-! §27 actual chosen measured regions for the four selected native box
branches; independently re-derived after the reset. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen.NativeBoxLocal
open LocalPoincare EdgeChart

def energyParameterBox {p : FourCoreScreen} (W : ActualNativeBoxAt p) : Set (ℝ×ℝ) :=
  nativeEnergyBox (W.native.coord p) (2*W.radius)

theorem actual_energy_parameter_box_measurable {p : FourCoreScreen} (W : ActualNativeBoxAt p) :
    MeasurableSet (energyParameterBox W) := measurableSet_Ioc.prod measurableSet_Ioc

theorem actual_energy_parameter_box_native {p : FourCoreScreen} (W : ActualNativeBoxAt p) :
    energyParameterBox W⊆actualScalarChartDomain W.native.chart :=
  (native_energy_box_subset_closed _ _).trans (native_box_inner_native W)

theorem actual_strict_cap_subset_closed_disk (v : Bool×Bool) :
    actualScalarChartDomain (.cap v)⊆capAreaDisk := by
  intro z hz
  change Real.sqrt (cornerNormSq z)<4 at hz
  exact (Real.sqrt_le_left (by norm_num)).mp hz.le

theorem actual_registered_cap_energy_region {p : FourCoreScreen} (W : ActualNativeBoxAt p)
    (v : Bool×Bool) (hW : W.native=originalCapOpenData v) :
    W.energyRegion=NativeBoxCap.actualCapRegion v (energyParameterBox W) := by
  let B := energyParameterBox W
  have hsub : B⊆actualScalarChartDomain (.cap v) := by
    have h := actual_energy_parameter_box_native W
    rw [hW] at h
    exact h
  change actualNativeBoxRegion W.native B = _
  rw [hW]
  ext x
  constructor
  · rintro ⟨h₁,h₂⟩
    have hp : x∈actualQuietCapPatch v := (show _ < resolvedCutoffSquare from h₁).le
    refine ⟨⟨x,hp⟩,?_,rfl⟩
    change ((actual_four_core_screen_chart v.1 v.2) ⟨x,hp⟩).val∈B
    change capNativeCoordinate v x∈B at h₂
    rwa [←actual_cap_native_coordinate_of_mem v x hp]
  · rintro ⟨q,hq,rfl⟩
    let e := actual_four_core_screen_chart v.1 v.2
    have hQ : cornerRad (e q).val<4 := hsub hq
    have hd := actual_cap_chart_old_distance v (e q)
    change actual_corner_dist_sq 8 8 v.1 v.2 (e.symm (e q)).val =
      (concreteWeldRadius (cornerRad (e q).val))^2 at hd
    rw [Homeomorph.symm_apply_apply] at hd
    have hn (r : ℝ) (hr : 0≤r) : 0≤concreteWeldRadius r := by
      have hh := concreteWeldRadius_increasing.monotone hr
      rwa [concreteWeldRadius_interior 0 (by norm_num)] at hh
    refine ⟨?_,?_⟩
    · change actual_corner_dist_sq 8 8 v.1 v.2 q.val < resolvedCutoffSquare
      rw [hd]
      change _<(concreteWeldRadius 4)^2
      exact (sq_lt_sq₀ (hn _ (Real.sqrt_nonneg _)) (hn _ (by norm_num))).2
        (concreteWeldRadius_increasing hQ)
    · change capNativeCoordinate v q.val∈B
      rw [actual_cap_native_coordinate_of_mem v q.val q.property]
      exact hq

theorem actual_registered_flat_energy_region {p : FourCoreScreen} (W : ActualNativeBoxAt p)
    (s : Bool) (hW : W.native=originalFlatOpenData s) :
    W.energyRegion=actualFlatRegion s (energyParameterBox W) := by
  let B := energyParameterBox W
  have hB : B⊆actualScalarChartDomain (.flat s) := by
    have h := actual_energy_parameter_box_native W
    rw [hW] at h
    exact h
  change actualNativeBoxRegion W.native B = _
  rw [hW]
  ext x
  change ((_ ∧ (_ ∧ _)) ∧ actualFlatCoords x ∈ B) ↔ _
  constructor
  · rintro ⟨⟨hs,_,he⟩,h⟩
    exact ⟨hs,h,he⟩
  · rintro ⟨hs,h,he⟩
    exact ⟨⟨hs,(hB h).1,he⟩,h⟩

theorem actual_registered_edge_energy_region {p : FourCoreScreen} (W : ActualNativeBoxAt p)
    (axis side : Bool) (hW : W.native=originalEdgeOpenData axis side) :
    W.energyRegion=quietEdgeRegion axis side (energyParameterBox W) := by
  let B := energyParameterBox W
  change actualNativeBoxRegion W.native B = _
  rw [hW]
  ext x
  change ((_ ∧ _) ∧ _) ↔ (_ ∧ (_ ∧ _))
  exact ⟨fun ⟨⟨hw,he⟩,hb⟩=>⟨hw,hb,he⟩,fun ⟨hw,hb,he⟩=>⟨⟨hw,he⟩,hb⟩⟩

theorem actual_registered_weld_energy_region {p : FourCoreScreen} (W : ActualNativeBoxAt p)
    (v : Bool×Bool) (hW : W.native=originalWeldOpenData v) :
    W.energyRegion=actualWeldOldRegion v (energyParameterBox W) := by
  let B := energyParameterBox W
  change actualNativeBoxRegion W.native B = _
  rw [hW]
  ext x
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨⟨x,hx⟩,?_,rfl⟩
    change (actual_weld_annulus_chart v ⟨x,hx⟩).val∈B
    change weldNativeCoordinate v x∈B at h
    rwa [←actual_weld_native_coordinate_of_mem v x hx]
  · rintro ⟨q,hq,rfl⟩
    refine ⟨q.property,?_⟩
    change weldNativeCoordinate v q.val∈B
    rw [actual_weld_native_coordinate_of_mem v q.val q.property]
    exact hq

#print axioms actual_registered_cap_energy_region
#print axioms actual_registered_flat_energy_region
#print axioms actual_registered_edge_energy_region
#print axioms actual_registered_weld_energy_region
end SAQG.Full.Gravity.ProductScreen.NativeBoxLocal
