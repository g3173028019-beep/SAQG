import Gravity.Section27ActualTaggedAtlas
import Gravity.Section27ActualCapWeldCovector
import Gravity.Section27ActualEdgeFlatCovector
import Gravity.Section27ActualWeightedTraceBound
import Gravity.Section27WeldQuietArea

/-! Chart-to-chart comparison of the actual single-height covector
energy with the original physical cap and strict exterior sheet
density. The inner/outer weld paths use the already verified genuine
coordinate derivatives. This file proves pointwise equality where
there is a strict cap or sheet owner; excluded zero-area loci are a
separate measured step. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen
open LocalPoincare EdgeChart

def actualOriginalNativeEnergy (j : ActualScalarChart) (u : actualSmoothHeightL2Core)
    (z : ℝ×ℝ) : ℝ :=
  let T := actualNativeInverseTriple j z
  let p := actualNativeCovector j u z
  dirichletQuad T.1 T.2.1 T.2.2 (p capE₀) (p capE₁)

theorem actual_original_native_cap_energy (v : Bool×Bool)
    (u : actualSmoothHeightL2Core) (z : ℝ×ℝ) :
    actualOriginalNativeEnergy (.cap v) u z=
      actualCapInverseEnergy z (actualNativeCovector (.cap v) u z capE₀,
        actualNativeCovector (.cap v) u z capE₁) := rfl

private theorem native_flat_quadratic (u : actualSmoothHeightL2Core) (s : Bool) (z : ℝ×ℝ) :
    actualOriginalNativeEnergy (.flat s) u z=
      let p := actualNativeCovector (.flat s) u z
      flatDot (p capE₀,p capE₁) (p capE₀,p capE₁) := by
  unfold actualOriginalNativeEnergy actualNativeInverseTriple
  dsimp only
  unfold dirichletQuad flatDot
  ring

private theorem native_edge_quadratic (u : actualSmoothHeightL2Core) (axis side : Bool) (z : ℝ×ℝ) :
    actualOriginalNativeEnergy (.edge axis side) u z=
      let p := actualNativeCovector (.edge axis side) u z
      flatDot (p capE₀,p capE₁) (p capE₀,p capE₁) := by
  unfold actualOriginalNativeEnergy actualNativeInverseTriple
  dsimp only
  unfold dirichletQuad flatDot
  ring

private theorem actual_cap_owner_unique {v w : Bool×Bool} {x : FourCoreScreen}
    (hv : x∈actualCapInterior v) (hw : x∈actualCapInterior w) : v=w := by
  apply Classical.byContradiction
  intro hn
  have hDiff : v.1≠w.1 ∨ v.2≠w.2 := by
    by_contra! h
    exact hn (Prod.ext h.1 h.2)
  exact (Set.disjoint_left.mp (actual_four_core_screen_charts_disjoint v.1 v.2 w.1 w.2 hDiff))
    (show actual_corner_dist_sq 8 8 v.1 v.2 x≤resolvedCutoffSquare from hv.le)
    (show actual_corner_dist_sq 8 8 w.1 w.2 x≤resolvedCutoffSquare from hw.le)

private theorem actual_cap_owner_not_exterior {v : Bool×Bool} {x : FourCoreScreen}
    (hv : x∈actualCapInterior v) (hE : x∈quietExterior) : False :=
  (lt_asymm (show actual_corner_dist_sq 8 8 v.1 v.2 x<resolvedCutoffSquare from hv)
    (show resolvedCutoffSquare<actual_corner_dist_sq 8 8 v.1 v.2 x from mem_iInter.mp hE v))

private theorem actual_flat_owner_unique {s t : Bool} {x : FourCoreScreen}
    (hs : x∈actualFlatRegion s strictFlatBox) (ht : x∈actualFlatRegion t strictFlatBox) : s=t := by
  have hs' : 0<sheetSign s*roofSignedDepth x := hs.1
  have ht' : 0<sheetSign t*roofSignedDepth x := ht.1
  cases s <;> cases t <;> simp [sheetSign] at hs' ht' ⊢ <;> linarith only [hs',ht']

private theorem actual_cap_owner_to_weld
    (v : Bool×Bool) (x : FourCoreScreen) (hc : x∈actualCapInterior v)
    (hw : x∈ActualWeldOpen v) :
    let z := capNativeCoordinate v x
    3<cornerRad z ∧ cornerRad z<4 ∧ weldNativeCoordinate v x=actual_cap_disk_weld z := by
  let z := capNativeCoordinate v x
  have hz : cornerRad z<4 := (originalCapOpenData v).coordDomain hc
  have hInv : capCartesianToScreen v z=x := (originalCapOpenData v).coordInverse x hc
  have hcl : x∈actualQuietCapPatch v := (show actual_corner_dist_sq 8 8 v.1 v.2 x<resolvedCutoffSquare from hc).le
  have hA := actual_weld_chart_agrees_with_native_cap v (⟨x,hw⟩ : ActualWeldOpen v) hcl
  have hwz : weldNativeCoordinate v x=actual_cap_disk_weld z := by
    exact (actual_weld_native_coordinate_of_mem v x hw).trans (hA.trans
      (congrArg actual_cap_disk_weld (actual_cap_native_coordinate_of_mem v x hcl)).symm)
  have hd : cornerNormSq z≤(4:ℝ)^2 := (Real.sqrt_le_iff).1 hz.le |>.2
  have hReg : capCartesianToScreen v z∈actualWeldOldRegion v univ := by
    rw [hInv]
    exact ⟨⟨x,hw⟩,mem_univ _,rfl⟩
  have hZ : z∈capCartesianToScreen v ⁻¹' actualWeldOldRegion v univ ∩ capAreaDisk :=
    ⟨hReg,hd⟩
  rw [actual_cap_weld_band_preimage] at hZ
  exact ⟨hZ.2.1,hz,hwz⟩

theorem actual_physical_cap_energy_matches_active_chart
    (v : Bool×Bool) (x : FourCoreScreen) (hc : x∈actualCapInterior v)
    (u : actualSmoothHeightL2Core) (j : ActualScalarChart)
    (hA : x∈(actualOriginalOpenData j).region) :
    actualOriginalNativeEnergy j u ((actualOriginalOpenData j).coord x)=
      actualOriginalNativeEnergy (.cap v) u (capNativeCoordinate v x) := by
  cases j with
  | cap w =>
    have h := actual_cap_owner_unique hc (show x∈actualCapInterior w from hA)
    subst w
    rfl
  | flat s =>
    exact (actual_cap_owner_not_exterior hc
      (show x∈quietExterior from (show x∈actualFlatRegion s strictFlatBox from hA).2.2)).elim
  | edge axis side =>
    exact (actual_cap_owner_not_exterior hc
      (show x∈quietExterior from (show x∈edgeWedge axis side∩quietExterior from hA).2)).elim
  | weld w =>
    have hw : x∈ActualWeldOpen w := hA
    have hwv : w=v := by
      by_contra hn
      exact Set.disjoint_left.mp (actual_other_cap_disjoint_from_this_open_weld (Ne.symm hn))
        (show x∈actualQuietCapPatch v from (show actual_corner_dist_sq 8 8 v.1 v.2 x<resolvedCutoffSquare from hc).le) hw
    subst w
    obtain ⟨h₁,h₂,hT⟩ := actual_cap_owner_to_weld v x hc hw
    change actualOriginalNativeEnergy (.weld v) u (weldNativeCoordinate v x)=_
    rw [hT,actual_original_native_cap_energy]
    exact (actual_cap_weld_covector_energy v u (capNativeCoordinate v x) h₁ h₂).symm

private theorem actual_open_edge_to_owned_flat (axis side s : Bool) {x : FourCoreScreen}
    (hs : x∈actualFlatRegion s strictFlatBox) (he : x∈edgeWedge axis side∩quietExterior) :
    let z := edgeCoords axis x
    z∈safeEdgeDomain axis side ∧ 0<sheetSign s*z.2 ∧ edgeNative axis side s z=actualFlatCoords x := by
  let z := edgeCoords axis x
  have hs' : 0<sheetSign s*roofSignedDepth x := hs.1
  have hz : 0<sheetSign s*z.2 := by
    change 0<sheetSign s*(8*roofSignedDepth x)
    rw [←mul_assoc,mul_comm (sheetSign s) 8,mul_assoc]
    exact mul_pos (by norm_num) hs'
  have hD := actual_edge_coordinates_safe_of_exterior axis side x he.1 he.2
  have hinv := (actual_edge_wedge_point_right_inverse axis side x he.1).2
  change edgeIntoQuiet axis side z=x at hinv
  rw [edgeIntoQuiet_on_half axis side s z hz.le] at hinv
  have hBox := actual_edge_half_native_box axis side s z hD.1 hz.le
  exact ⟨hD,hz,(actual_flat_coords_roundtrip s _ hBox).symm.trans (congrArg actualFlatCoords hinv)⟩

theorem actual_physical_flat_energy_matches_active_chart
    (s : Bool) (x : FourCoreScreen) (hs : x∈actualFlatRegion s strictFlatBox)
    (u : actualSmoothHeightL2Core) (j : ActualScalarChart)
    (hA : x∈(actualOriginalOpenData j).region) :
    actualOriginalNativeEnergy j u ((actualOriginalOpenData j).coord x)=
      actualOriginalNativeEnergy (.flat s) u (actualFlatCoords x) := by
  cases j with
  | cap v => exact (actual_cap_owner_not_exterior (v:=v)
      (show x∈actualCapInterior v from hA) hs.2.2).elim
  | flat t =>
    have h := actual_flat_owner_unique hs (show x∈actualFlatRegion t strictFlatBox from hA)
    subst t
    rfl
  | edge k t =>
    obtain ⟨hz,hh,hE⟩ := actual_open_edge_to_owned_flat k t s hs hA
    change actualOriginalNativeEnergy (.edge k t) u (edgeCoords k x)=_
    rw [native_edge_quadratic,native_flat_quadratic,←hE]
    exact actual_edge_flat_covector_energy k t s u (edgeCoords k x) hz hh
  | weld v =>
    have hw : x∈ActualWeldOpen v := hA
    let z := actualFlatCoords x
    have hb : z∈strictFlatBox := hs.2.1
    have hbox : z∈flatAreaBox := ⟨⟨hb.1.1.le,hb.1.2.le⟩,⟨hb.2.1.le,hb.2.2.le⟩⟩
    have hi : concreteFlatSheet s z=x := actual_quiet_flat_region_right_inverse s x hs
    have hw' : concreteFlatSheet s z∈ActualWeldOpen v := hi.symm ▸ hw
    have hZ : weldNativeCoordinate v x=concreteFlatToWeldOld v s z := by
      rw [actual_weld_native_coordinate_of_mem v x hw,←actual_flat_weld_old_coords_eq_chart v s z hbox hw']
      exact congrArg (fun P : ActualWeldOpen v=>(actual_weld_annulus_chart v P).val) (Subtype.ext hi.symm)
    change actualOriginalNativeEnergy (.weld v) u (weldNativeCoordinate v x)=_
    rw [hZ,native_flat_quadratic]
    exact (actual_flat_weld_covector_energy v s u z hb hw').symm

theorem actual_native_box_active_quadratic {p : FourCoreScreen} (W : ActualNativeBoxAt p)
    (hT : ActualIsOriginalBox W) (u : actualSmoothHeightL2Core) {x : FourCoreScreen}
    (hx : x∈W.tracePatch.region) :
    actualSinglePatchQuadratic W.tracePatch u x=
      actualOriginalNativeEnergy W.native.chart u ((actualOriginalOpenData W.native.chart).coord x) := by
  unfold actualSinglePatchQuadratic actualOriginalNativeEnergy
  simp only [actualTraceA,actualTraceB,actualTraceC,actualRestrictedCoordinateScalar,
    actualRestrictedCovector,indicator_of_mem hx,Function.comp_apply]
  have H : W.tracePatch.coord=(actualOriginalOpenData W.native.chart).coord := congrArg ActualNativeOpenData.coord hT
  rw [H]
  rfl

#print axioms actual_original_native_cap_energy
#print axioms actual_physical_cap_energy_matches_active_chart
#print axioms actual_physical_flat_energy_matches_active_chart
#print axioms actual_native_box_active_quadratic
end SAQG.Full.Gravity.ProductScreen
end
