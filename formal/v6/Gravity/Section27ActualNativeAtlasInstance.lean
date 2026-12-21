import Gravity.Section27ActualCompactCovectorAtlas
import Gravity.Section27ActualPointClassification

/-! The finite compact covector atlas exists for this original sewn
four-core screen. Geometry's all-point strict classification is reused,
then its actual native cap/flat/edge/weld readouts build genuine nested
coordinate boxes. This does not assert the Poincare estimates on boxes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Topology MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen
open LocalPoincare EdgeChart

def actualCapInterior (v : Bool×Bool) : Set FourCoreScreen :=
  {p | actual_corner_dist_sq 8 8 v.1 v.2 p<resolvedCutoffSquare}

private def totalNativeCoord (S : Set FourCoreScreen) (f : S→(ℝ×ℝ)) (p : FourCoreScreen) : ℝ×ℝ := by
  classical
  exact if h : p∈S then f ⟨p,h⟩ else (0,0)

private theorem totalNativeCoord_of_mem {S : Set FourCoreScreen}
    (f : S→(ℝ×ℝ)) {p : FourCoreScreen} (hp : p∈S) :
    totalNativeCoord S f p=f ⟨p,hp⟩ := by simp [totalNativeCoord,hp]

private theorem totalNativeCoord_continuousOn {S T : Set FourCoreScreen} {f : S→(ℝ×ℝ)}
    (hf : Continuous f) (hT : T⊆S) : ContinuousOn (totalNativeCoord S f) T := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h0 : Continuous (fun p : T=> f (⟨p.val,hT p.property⟩ : S)) :=
    hf.comp (continuous_subtypeVal.subtype_mk _)
  convert h0 using 1
  funext p
  exact totalNativeCoord_of_mem f (hT p.property)

def capNativeCoordinate (v : Bool×Bool) : FourCoreScreen→(ℝ×ℝ) :=
  totalNativeCoord {p | actual_corner_dist_sq 8 8 v.1 v.2 p≤resolvedCutoffSquare}
    (fun p=>((actual_four_core_screen_chart v.1 v.2) p).val)

def weldNativeCoordinate (v : Bool×Bool) : FourCoreScreen→(ℝ×ℝ) :=
  totalNativeCoord (ActualWeldOpen v) (fun p=>(actual_weld_annulus_chart v p).val)

theorem actual_cap_native_coordinate_of_mem (v : Bool×Bool) (p : FourCoreScreen)
    (hp : p∈actualQuietCapPatch v) :
    capNativeCoordinate v p=((actual_four_core_screen_chart v.1 v.2) ⟨p,hp⟩).val :=
  totalNativeCoord_of_mem _ hp

theorem actual_weld_native_coordinate_of_mem (v : Bool×Bool) (p : FourCoreScreen)
    (hp : p∈ActualWeldOpen v) :
    weldNativeCoordinate v p=(actual_weld_annulus_chart v ⟨p,hp⟩).val :=
  totalNativeCoord_of_mem _ hp

def originalCapOpenData (v : Bool×Bool) : ActualNativeOpenData where
  chart := .cap v
  region := actualCapInterior v
  regionOpen := isOpen_lt (actual_corner_dist_sq_continuous 8 8 v.1 v.2) continuous_const
  coord := capNativeCoordinate v
  coordContinuous := totalNativeCoord_continuousOn
    (continuous_subtypeVal.comp (actual_four_core_screen_chart v.1 v.2).continuous)
    (fun _ hp=>(show _ < resolvedCutoffSquare from hp).le)
  coordDomain := by
    intro p hp
    have hp' : p∈actualQuietCapPatch v := (show _ < resolvedCutoffSquare from hp).le
    rw [actual_cap_native_coordinate_of_mem v p hp']
    let P : ResolvedCornerPatch v.1 v.2 := ⟨p,hp'⟩
    let z := actual_four_core_screen_chart v.1 v.2 P
    change cornerRad z.val<4
    have hDist := actual_cap_chart_old_distance v z
    change actual_corner_dist_sq 8 8 v.1 v.2
      (((actual_four_core_screen_chart v.1 v.2).symm ((actual_four_core_screen_chart v.1 v.2) P)).val)=_ at hDist
    rw [Homeomorph.symm_apply_apply] at hDist
    have hS : (concreteWeldRadius (cornerRad z.val))^2<(concreteWeldRadius 4)^2 := hDist ▸ hp
    have hn (r : ℝ) (hr : 0≤r) : 0≤concreteWeldRadius r := by
      have h := concreteWeldRadius_increasing.monotone hr
      rwa [concreteWeldRadius_interior 0 (by norm_num)] at h
    exact concreteWeldRadius_increasing.lt_iff_lt.mp
      ((sq_lt_sq₀ (hn _ (Real.sqrt_nonneg _)) (hn _ (by norm_num))).mp hS)
  coordInverse := by
    intro p hp
    have hp' : p∈actualQuietCapPatch v := (show _ < resolvedCutoffSquare from hp).le
    rw [actual_cap_native_coordinate_of_mem v p hp']
    let P : ResolvedCornerPatch v.1 v.2 := ⟨p,hp'⟩
    let e := actual_four_core_screen_chart v.1 v.2
    have hCl : clampCap (e P).val=e P :=
      Subtype.ext (actual_clamp_cap_is_exact _ (e P).property)
    change (e.symm (clampCap (e P).val)).val=p
    rw [hCl,Homeomorph.symm_apply_apply]

def originalFlatOpenData (s : Bool) : ActualNativeOpenData where
  chart := .flat s
  region := actualFlatRegion s strictFlatBox
  regionOpen := actual_flat_region_open s (isOpen_Ioo.prod isOpen_Ioo)
  coord := actualFlatCoords
  coordContinuous := actual_flat_coords_continuous.continuousOn
  coordDomain := by
    intro p hp
    refine ⟨hp.2.1,?_⟩
    change concreteFlatSheet s (actualFlatCoords p)∈quietExterior
    rw [actual_quiet_flat_region_right_inverse s p hp]
    exact hp.2.2
  coordInverse := actual_quiet_flat_region_right_inverse s

def originalEdgeOpenData (axis side : Bool) : ActualNativeOpenData where
  chart := .edge axis side
  region := edgeWedge axis side∩quietExterior
  regionOpen := (edgeWedge_open axis side).inter quietExterior_open
  coord := edgeCoords axis
  coordContinuous := (edgeCoords_continuous axis).continuousOn
  coordDomain := fun p hp=>actual_edge_coordinates_safe_of_exterior axis side p hp.1 hp.2
  coordInverse := fun p hp=>(actual_edge_wedge_point_right_inverse axis side p hp.1).2

def originalWeldOpenData (v : Bool×Bool) : ActualNativeOpenData where
  chart := .weld v
  region := ActualWeldOpen v
  regionOpen := actual_weld_open_is_open v
  coord := weldNativeCoordinate v
  coordContinuous := totalNativeCoord_continuousOn
    (continuous_subtypeVal.comp (actual_weld_annulus_chart v).continuous) (Subset.rfl)
  coordDomain := by
    intro p hp
    rw [actual_weld_native_coordinate_of_mem v p hp]
    exact (actual_weld_annulus_chart v ⟨p,hp⟩).property
  coordInverse := by
    intro p hp
    rw [actual_weld_native_coordinate_of_mem v p hp,
      actual_scalar_weld_native_inverse v (actual_weld_annulus_chart v ⟨p,hp⟩),
      Homeomorph.symm_apply_apply]

theorem actual_four_core_nested_native_box (p : FourCoreScreen) : Nonempty (ActualNativeBoxAt p) := by
  rcases original_actual_four_core_point_geometric_classification p with hc|hf|he|hw
  · obtain ⟨v,hv⟩ := hc
    exact actual_native_open_data_has_nested_box (originalCapOpenData v) hv
  · obtain ⟨s,hs⟩ := hf
    exact actual_native_open_data_has_nested_box (originalFlatOpenData s) hs
  · obtain ⟨k,s,_,hW,hE⟩ := he
    exact actual_native_open_data_has_nested_box (originalEdgeOpenData k s) ⟨hW,hE⟩
  · obtain ⟨v,_,hW⟩ := hw
    exact actual_native_open_data_has_nested_box (originalWeldOpenData v) hW

theorem actual_four_core_finite_compact_covector_atlas :
    ∃ J : Finset FourCoreScreen,J.Nonempty ∧
      ∃ W : ∀ p : J,ActualNativeBoxAt p.val,
        (∀ p,∃ i : J,p∈(W i).testRegion) ∧
        ∀ p,∃ i : J,p∈(W i).tracePatch.region :=
  actual_compact_nested_covector_atlas actual_four_core_nested_native_box

#print axioms actual_cap_native_coordinate_of_mem
#print axioms actual_weld_native_coordinate_of_mem
#print axioms originalCapOpenData
#print axioms originalFlatOpenData
#print axioms originalEdgeOpenData
#print axioms originalWeldOpenData
#print axioms actual_four_core_nested_native_box
#print axioms actual_four_core_finite_compact_covector_atlas
end SAQG.Full.Gravity.ProductScreen
end
