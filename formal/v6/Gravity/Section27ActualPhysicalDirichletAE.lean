import Gravity.Section27ActualPhysicalTraceEnergy
import Gravity.Section27WeldBoundaryMeasure

/-! The original physical Dirichlet density is recovered a.e. from
any tagged finite trace, not just controlled by its weighted energy.
The ordinary straight exterior seam is null because each actual
unfolded chart pushes the measured line forward, and the four
circular welds already have zero quiet area. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace
namespace SAQG.Full.Gravity.ProductScreen
open LocalPoincare EdgeChart

local instance physicalDirichletMeasure : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance physicalDirichletBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

private def straightEdgeCoordLine (axis side : Bool) : Set (ℝ×ℝ) :=
  safeEdgeDomain axis side∩{z | z.2=0}

private theorem actual_one_straight_exterior_overlap_null (axis side : Bool) :
    actualFourCoreQuietArea (quietEdgeRegion axis side (straightEdgeCoordLine axis side))=0 := by
  let B := straightEdgeCoordLine axis side
  have hB : MeasurableSet B :=
    (safeEdgeDomain_open axis side).measurableSet.inter
      (isClosed_eq continuous_snd continuous_const).measurableSet
  have hNull : (volume : Measure (ℝ×ℝ)) B=0 :=
    measure_mono_null inter_subset_right actual_unfolded_edge_line_area_zero
  apply Measure.restrict_eq_zero.mp
  rw [actual_quiet_edge_restrict_cartesian_pushforward axis side hB inter_subset_left,
    Measure.restrict_eq_zero.mpr hNull,Measure.map_zero]

theorem actual_exterior_straight_seams_quiet_null :
    actualFourCoreQuietArea {p | p∈quietExterior ∧ roofSignedDepth p=0}=0 := by
  have hNull : actualFourCoreQuietArea
      (⋃ v : Bool×Bool,quietEdgeRegion v.1 v.2 (straightEdgeCoordLine v.1 v.2))=0 :=
    measure_iUnion_null (fun v=>actual_one_straight_exterior_overlap_null v.1 v.2)
  apply measure_mono_null _ hNull
  intro x hx
  have hE : x∈quietExterior := hx.1
  have hZ : (specimenRoof x).val.2.2=0 := hx.2
  rcases actual_specific_spherical_atlas_covers x with hc|hf|he|he
  · obtain ⟨v,w,hv⟩ := hc
    have ha : resolvedCutoffSquare<actual_corner_dist_sq 8 8 v w x := mem_iInter.mp hE (v,w)
    exact (lt_asymm hv ha).elim
  · exact (hf hZ).elim
  · obtain ⟨s,h₁,h₂⟩ := he
    have hw : x∈edgeWedge true s := ⟨h₁,h₂⟩
    have hz := actual_edge_coordinates_safe_of_exterior true s x hw hE
    exact mem_iUnion.mpr ⟨(true,s),hw,⟨hz,by simp [edgeCoords,hx.2]⟩,hE⟩
  · obtain ⟨s,h₁,h₂⟩ := he
    have hw : x∈edgeWedge false s := ⟨h₁,h₂⟩
    have hz := actual_edge_coordinates_safe_of_exterior false s x hw hE
    exact mem_iUnion.mpr ⟨(false,s),hw,⟨hz,by simp [edgeCoords,hx.2]⟩,hE⟩

theorem actual_original_physical_cap_or_sheet_ae :
    ∀ᵐ x ∂actualFourCoreQuietArea,
      (∃ v : Bool×Bool,x∈actualCapInterior v) ∨ (∃ s : Bool,x∈actualFlatRegion s strictFlatBox) := by
  have hW : ∀ᵐ x ∂actualFourCoreQuietArea,x∉⋃ v : Bool×Bool,actualWeldBoundary v :=
    ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using original_four_circular_welds_quiet_null)
  have hE : ∀ᵐ x ∂actualFourCoreQuietArea, x∉{p | p∈quietExterior ∧ roofSignedDepth p=0} :=
    ae_iff.mpr (by simpa using actual_exterior_straight_seams_quiet_null)
  filter_upwards [hW,hE] with x hw he
  rcases original_actual_four_core_point_geometric_classification x with hc|hf|hedge|hweld
  · exact .inl hc
  · exact .inr hf
  · obtain ⟨_,_,hZ,_,hE⟩ := hedge
    exact (he ⟨hE,hZ⟩).elim
  · obtain ⟨v,hv,_⟩ := hweld
    exact (hw (mem_iUnion.mpr ⟨v,hv⟩)).elim

/-- Original cap cofactor / strict flat sheet expression, with zero
extension only on the proved null boundaries. This is independent of
the finite trace cover and uses precisely the actual native potential. -/
def actualPhysicalDirichletDensity (u : actualSmoothHeightL2Core) (x : FourCoreScreen) : ℝ := by
  classical
  exact if hc : ∃ v : Bool×Bool,x∈actualCapInterior v then
    let v := Classical.choose hc
    actualOriginalNativeEnergy (.cap v) u (capNativeCoordinate v x)
  else if hf : ∃ s : Bool,x∈actualFlatRegion s strictFlatBox then
    let s := Classical.choose hf
    actualOriginalNativeEnergy (.flat s) u (actualFlatCoords x)
  else 0

private theorem activeNativeQuadratic_matches
    {p : FourCoreScreen} (W : ActualNativeBoxAt p) (hT : ActualIsOriginalBox W)
    (u : actualSmoothHeightL2Core) {x : FourCoreScreen} (hx : x∈W.tracePatch.region)
    (hGood : (∃ v : Bool×Bool,x∈actualCapInterior v) ∨ ∃ s : Bool,x∈actualFlatRegion s strictFlatBox) :
    actualSinglePatchQuadratic W.tracePatch u x=actualPhysicalDirichletDensity u x := by
  classical
  have hR₀ : x∈W.native.region := hx.1
  have hR : x∈(actualOriginalOpenData W.native.chart).region := by rwa [←hT]
  rw [actual_native_box_active_quadratic W hT u hx]
  unfold actualPhysicalDirichletDensity
  by_cases hC : ∃ v : Bool×Bool,x∈actualCapInterior v
  · rw [dite_eq_left hC]
    exact actual_physical_cap_energy_matches_active_chart _ x (Classical.choose_spec hC) u _ hR
  · have hF := hGood.resolve_left hC
    rw [dite_eq_right hC,dite_eq_left hF]
    exact actual_physical_flat_energy_matches_active_chart _ x (Classical.choose_spec hF) u _ hR

theorem actual_tagged_atlas_energy_equals_physical_ae {I : Type*} [Fintype I]
    (p : I→FourCoreScreen) (W : ∀ i,ActualNativeBoxAt (p i))
    (hT : ∀ i,ActualIsOriginalBox (W i))
    (hCov : ∀ x,∃ i,x∈(W i).tracePatch.region)
    (u : actualSmoothHeightL2Core) :
    actualCovectorAtlasEnergy (fun i=>(W i).tracePatch) u=ᵐ[actualFourCoreQuietArea]
      actualPhysicalDirichletDensity u := by
  classical
  let A := fun i=>(W i).tracePatch
  filter_upwards [actual_original_physical_cap_or_sheet_ae] with x hx
  change (∑ i,actualCovectorWeight A i x*actualSinglePatchQuadratic (A i) u x)=_
  calc
    _ = ∑ i,actualCovectorWeight A i x*actualPhysicalDirichletDensity u x := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x∈(A i).region
      · rw [activeNativeQuadratic_matches (W i) (hT i) u hi hx]
      · have h0 : actualCovectorWeight A i x=0 := by
          simp [actualCovectorWeight,AtlasTrace.coverWeight,AtlasTrace.inChart,hi]
        rw [h0,zero_mul,zero_mul]
    _ = _ := by
      rw [←Finset.sum_mul]
      change (∑ i,AtlasTrace.coverWeight (fun j=>(A j).region) i x)*_=_
      rw [AtlasTrace.coverWeight_sum _ hCov x,one_mul]

theorem actual_tagged_trace_physical_dirichlet_integral {I : Type*} [Fintype I]
    (p : I→FourCoreScreen) (W : ∀ i,ActualNativeBoxAt (p i))
    (hT : ∀ i,ActualIsOriginalBox (W i))
    (hCov : ∀ x,∃ i,x∈(W i).tracePatch.region)
    (u : actualSmoothHeightL2Core) :
    (∫ x,‖actualLinearCovectorTrace (fun i=>(W i).tracePatch) hCov u x‖^2 ∂actualFourCoreQuietArea)=
      ∫ x,actualPhysicalDirichletDensity u x ∂actualFourCoreQuietArea :=
  (actual_linear_covector_trace_dirichlet_integral _ hCov u).trans
    (integral_congr_ae (actual_tagged_atlas_energy_equals_physical_ae p W hT hCov u))

def actualPhysicalDirichletPair (u v : actualSmoothHeightL2Core) (x : FourCoreScreen) : ℝ :=
  (actualPhysicalDirichletDensity (u+v) x-actualPhysicalDirichletDensity u x-
    actualPhysicalDirichletDensity v x)/2

theorem actual_tagged_trace_physical_energy_pair_ae {I : Type*} [Fintype I]
    (p : I→FourCoreScreen) (W : ∀ i,ActualNativeBoxAt (p i))
    (hT : ∀ i,ActualIsOriginalBox (W i))
    (hCov : ∀ x,∃ i,x∈(W i).tracePatch.region)
    (u v : actualSmoothHeightL2Core) :
    let d := actualLinearCovectorTrace (fun i=>(W i).tracePatch) hCov
    (fun x=>⟪d u x,d v x⟫_ℝ) =ᵐ[actualFourCoreQuietArea] actualPhysicalDirichletPair u v := by
  let A := fun i=>(W i).tracePatch
  let d := actualLinearCovectorTrace A hCov
  have hnorm (z : actualSmoothHeightL2Core) :
      (fun x=>‖d z x‖^2)=ᵐ[actualFourCoreQuietArea] actualPhysicalDirichletDensity z := by
    have ha := actual_tagged_atlas_energy_equals_physical_ae p W hT hCov z
    filter_upwards [actual_linear_covector_trace_represents A hCov z,ha] with x hx hA
    rw [hx,←hA]
    exact AtlasTrace.patch_gradient_norm_sq _ _ _ _ _ _ x
      (fun i=>AtlasTrace.coverWeight_nonneg (fun j=>(A j).region) i x)
      (fun i h=>actual_trace_coefficients_positive (A i)
        ((AtlasTrace.coverWeight_pos_iff (fun j=>(A j).region) hCov i x).mp h))
  have hadd : ⇑(d (u+v))=ᵐ[actualFourCoreQuietArea] ⇑(d u)+⇑(d v) := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [hnorm u,hnorm v,hnorm (u+v),hadd] with x hu hv huv ha
  change ‖d u x‖^2=actualPhysicalDirichletDensity u x at hu
  change ‖d v x‖^2=actualPhysicalDirichletDensity v x at hv
  change ‖d (u+v) x‖^2=actualPhysicalDirichletDensity (u+v) x at huv
  change d (u+v) x=d u x+d v x at ha
  unfold actualPhysicalDirichletPair
  rw [←hu,←hv,←huv,ha,norm_add_sq_real]
  ring

#print axioms actual_exterior_straight_seams_quiet_null
#print axioms actual_original_physical_cap_or_sheet_ae
#print axioms actual_tagged_atlas_energy_equals_physical_ae
#print axioms actual_tagged_trace_physical_dirichlet_integral
#print axioms actual_tagged_trace_physical_energy_pair_ae
end SAQG.Full.Gravity.ProductScreen
end
