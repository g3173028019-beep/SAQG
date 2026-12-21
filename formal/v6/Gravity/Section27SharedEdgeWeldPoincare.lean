import Gravity.Section27SharedNativeBoxRegions
import Gravity.Section27QuietEdgePoincare
import Gravity.Section27CircularWeldPoincare

/-! Shared local dispatch on true unfolded edge and circular weld.
Re-derived after reset, using the original physical densities. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen.NativeBoxLocal
open CoverPoincare LocalPoincare EdgeChart WeldPoincare

local instance sharedEdgeWeldMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance sharedEdgeWeldBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

theorem original_actual_shared_edge_box_poincare {p : FourCoreScreen}
    (W : ActualNativeBoxAt p) (axis side : Bool)
    (hW : W.native=originalEdgeOpenData axis side) :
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
  have hj : W.native.chart=.edge axis side := congrArg ActualNativeOpenData.chart hW
  have hsub : rectDomain a b c d⊆safeEdgeDomain axis side := by
    have h := actual_energy_parameter_box_native W
    rwa [hj] at h
  refine ⟨2*max ((b-a)^2) ((d-c)^2),by positivity,?_⟩
  intro u
  let H := actualSmoothRepresentative u
  obtain ⟨f,X,Y,_,hX,hY,hEq,hD⟩ := actual_box_derivative_extensions W u
  have hDx (x) (hx : x∈Icc a b) (y) (hy : y∈Icc c d) :
      HasDerivAt (fun q=>actualEdgePull axis side H (q,y)) (X (x,y)) x := by
    have h := (hD (x,y) ⟨hx,hy⟩).2.2.1
    rw [hj] at h
    exact h
  have hDy (x) (hx : x∈Icc a b) (y) (hy : y∈Icc c d) :
      HasDerivAt (fun q=>actualEdgePull axis side H (x,q)) (Y (x,y)) y := by
    have h := (hD (x,y) ⟨hx,hy⟩).2.2.2
    rw [hj] at h
    exact h
  have h := original_quiet_unfolded_edge_poincare axis side hab hcd hsub H H.continuous
    X Y hX hY hDx hDy
  let m := rectangleMean a b c d (actualEdgePull axis side H)
  have hR : W.energyRegion=quietEdgeRegion axis side (rectDomain a b c d) :=
    actual_registered_edge_energy_region W axis side hW
  have hQ :
      (∫ x in W.energyRegion,actualEdgeRegionEnergy axis X Y x ∂actualFourCoreQuietArea)=
        ∫ x in W.energyRegion,actualSinglePatchQuadratic W.tracePatch u x ∂actualFourCoreQuietArea := by
    apply setIntegral_congr_fun (actual_native_box_energy_measurable W)
    intro x hx
    have he := actual_single_box_quadratic_with_native_extensions W u X Y
      (fun q hq => (hEq q hq).2) hx
    have hz : W.native.coord x=edgeCoords axis x := by rw [hW]; rfl
    dsimp only at he
    rw [hj,hz] at he
    rw [actual_edge_energy_cartesian,←he]
    unfold actualNativeInverseTriple dirichletQuad
    ring
  refine ⟨m,(actual_native_box_variance_patch_le_energy W u m).trans ?_⟩
  rw [←hQ,hR]
  exact h

theorem original_actual_shared_weld_box_poincare {p : FourCoreScreen}
    (W : ActualNativeBoxAt p) (v : Bool×Bool) (hW : W.native=originalWeldOpenData v) :
    ∃ K≥0,∀ u : actualSmoothHeightL2Core,∃ m : ℝ,
      varianceAbout actualFourCoreQuietArea W.testRegion (actualSmoothRepresentative u) m≤
        K*(∫ x in W.energyRegion,actualSinglePatchQuadratic W.tracePatch u x ∂actualFourCoreQuietArea) := by
  let z := W.native.coord p
  let r := W.radius
  let a := z.1-2*r
  let b := z.1+2*r
  let c := z.2-2*r
  let d := z.2+2*r
  let D := rectDomain a b c d
  have hr : 0<2*r := mul_pos (by norm_num) W.radiusPos
  have hab : a<b := (sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr)
  have hcd : c<d := (sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr)
  have hj : W.native.chart=.weld v := congrArg ActualNativeOpenData.chart hW
  have hbox : Icc a b×ˢ Icc c d⊆OldWeldAnnulus := by
    have h := native_box_inner_native W
    rwa [hj] at h
  have hD : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioc
  let K := oldWeldBoxBound*(2*max ((b-a)^2) ((d-c)^2))
  refine ⟨K,mul_nonneg actual_old_weld_box_bound_nonnegative (by positivity),?_⟩
  intro u
  let H := actualSmoothRepresentative u
  let Q := actualSinglePatchQuadratic W.tracePatch u
  obtain ⟨f,X,Y,hf,hX,hY,hEq,hDeriv⟩ := actual_box_derivative_extensions W u
  have hDx (x) (hx : x∈Icc a b) (y) (hy : y∈Icc c d) :
      HasDerivAt (fun q=>f (q,y)) (X (x,y)) x := (hDeriv (x,y) ⟨hx,hy⟩).1
  have hDy (x) (hx : x∈Icc a b) (y) (hy : y∈Icc c d) :
      HasDerivAt (fun q=>f (x,q)) (Y (x,y)) y := (hDeriv (x,y) ⟨hx,hy⟩).2.1
  have h := original_actual_weld_cartesian_box_poincare hab hcd hbox f X Y hf hX hY hDx hDy
  let m := rectangleMean a b c d f
  have hR : W.energyRegion=actualWeldOldRegion v D := actual_registered_weld_energy_region W v hW
  have hsub : D⊆Icc a b×ˢ Icc c d := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hV :
      (∫ x in W.energyRegion,(H x-m)^2 ∂actualFourCoreQuietArea)=
        ∫ q in D,(f q-m)^2 ∂ActualWeldOldArea := by
    have hVm : Measurable (fun x : FourCoreScreen=>(H x-m)^2) :=
      ((H.continuous.sub continuous_const).pow 2).measurable
    rw [hR,original_circular_weld_integral_transport v hD _ hVm]
    apply setIntegral_congr_fun hD
    intro q hq
    have hm := (hEq q (hsub hq)).1
    rw [hj] at hm
    change f q=H (oldWeldIntoQuiet v q) at hm
    change (H (oldWeldIntoQuiet v q)-m)^2=(f q-m)^2
    rw [hm]
  have hQ :
      (∫ x in W.energyRegion,Q x ∂actualFourCoreQuietArea)=
        ∫ q in D,4*cornerRad q*((X q)^2+(Y q)^2) ∂ActualWeldOldArea := by
    rw [hR,original_circular_weld_integral_transport v hD _ (actual_single_patch_quadratic_measurable _ _)]
    apply setIntegral_congr_fun hD
    intro q hq
    let e := actual_weld_annulus_chart v
    let q' : OldWeldAnnulus := ⟨q,hbox (hsub hq)⟩
    let x := (e.symm q').val
    have hqx : oldWeldIntoQuiet v q=x := actual_scalar_weld_native_inverse v q'
    change Q (oldWeldIntoQuiet v q)=_
    rw [hqx]
    have hx : x∈W.energyRegion := by
      rw [hR]
      refine ⟨e.symm q',?_,rfl⟩
      change (e (e.symm q')).val∈D
      rw [Homeomorph.apply_symm_apply]
      exact hq
    have hz : W.native.coord x=q := by
      rw [hW]
      change weldNativeCoordinate v x=q
      rw [actual_weld_native_coordinate_of_mem v x (e.symm q').property,Homeomorph.apply_symm_apply]
    have he := actual_single_box_quadratic_with_native_extensions W u X Y
      (fun w hw => (hEq w hw).2) hx
    dsimp only at he
    rw [hj,hz] at he
    rw [show Q x=actualSinglePatchQuadratic W.tracePatch u x from rfl,←he]
    unfold actualNativeInverseTriple dirichletQuad
    ring
  refine ⟨m,(actual_native_box_variance_patch_le_energy W u m).trans ?_⟩
  change (∫ x in W.energyRegion,(H x-m)^2 ∂actualFourCoreQuietArea)≤
    K*(∫ x in W.energyRegion,Q x ∂actualFourCoreQuietArea)
  rw [hV,hQ]
  exact h

#print axioms original_actual_shared_edge_box_poincare
#print axioms original_actual_shared_weld_box_poincare
end SAQG.Full.Gravity.ProductScreen.NativeBoxLocal
