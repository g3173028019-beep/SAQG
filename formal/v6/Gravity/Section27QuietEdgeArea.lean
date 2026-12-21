import Gravity.Section27QuietEdgeChart
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Exact quiet-area change of variables across the unfolded two-sheet
edge. Each native branch is reflection/translation with Jacobian
absolute value one. The common straight edge has zero area, so the
two half-box measures add to one full Euclidean area. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set MeasureTheory MeasureTheory.Measure Topology Function
namespace SAQG.Full.Gravity.ProductScreen.EdgeChart

local instance : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance : BorelSpace FourCoreScreen := ⟨rfl⟩

def edgeNativeHomeomorph (axis side sheet : Bool) : (ℝ×ℝ) ≃ₜ (ℝ×ℝ) where
  toFun := edgeNative axis side sheet
  invFun := edgeUnfoldNative axis side sheet
  left_inv := edgeNative_left_inverse axis side sheet
  right_inv := edgeNative_right_inverse axis side sheet
  continuous_toFun := edgeNative_continuous axis side sheet
  continuous_invFun := edgeUnfoldNative_continuous axis side sheet

private theorem edge_normal_affine_measurePreserving (side sheet : Bool) :
    MeasurePreserving (fun t : ℝ => sheetSign side*(8-sheetSign sheet*t)) volume volume := by
  have h₁ (c : ℝ) : MeasurePreserving (fun t : ℝ => c+t) volume volume :=
    ⟨measurable_const_add c,map_add_left_eq_self (volume : Measure ℝ) c⟩
  have h0 : MeasurePreserving (fun t : ℝ => -t) volume volume :=
    ⟨measurable_neg,by simpa using
      Real.map_volume_mul_left (a:=(-1:ℝ)) (by norm_num)⟩
  have h₂ (c : ℝ) : MeasurePreserving (fun t : ℝ => c+ -t) volume volume :=
    (h₁ c).comp h0
  cases side <;> cases sheet
  · convert h₂ (-8) using 1
    funext x
    simp [sheetSign]; ring
  · convert h₁ (-8) using 1
    funext x
    simp [sheetSign]; ring
  · convert h₁ 8 using 1
    funext x
    simp [sheetSign]
  · convert h₂ 8 using 1
    funext x
    simp [sheetSign]; ring

private theorem edge_axis_measurePreserving (axis : Bool) :
    MeasurePreserving (axisSwap axis) volume volume := by
  cases axis
  · exact MeasurePreserving.id _
  · refine ⟨(axisSwap_continuous true).measurable,?_⟩
    change Measure.map Prod.swap (volume : Measure (ℝ×ℝ))=volume
    rw [Measure.volume_eq_prod,Measure.prod_swap]

theorem actual_edge_native_preserves_volume (axis side sheet : Bool) :
    MeasurePreserving (edgeNative axis side sheet) volume volume := by
  let f (t : ℝ) := sheetSign side*(8-sheetSign sheet*t)
  have hf : MeasurePreserving f volume volume := edge_normal_affine_measurePreserving side sheet
  have hprod : MeasurePreserving (Prod.map id f) (volume : Measure (ℝ×ℝ)) volume := by
    refine ⟨measurable_id.prodMap hf.measurable,?_⟩
    rw [Measure.volume_eq_prod,←Measure.map_prod_map _ _ measurable_id hf.measurable,
      Measure.map_id,hf.map_eq]
  exact (edge_axis_measurePreserving axis).comp hprod

theorem actual_unfolded_edge_line_area_zero :
    (volume : Measure (ℝ×ℝ)) {z | z.2=0}=0 := by
  have he : {z : ℝ×ℝ | z.2=0}=univ ×ˢ ({0} : Set ℝ) := by
    ext z
    simp
  rw [he,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero]

private theorem actual_closed_half_edge_cover (B : Set (ℝ×ℝ)) :
    (B∩closedHalfEdge false) ∪ (B∩closedHalfEdge true)=B := by
  ext z
  constructor
  · rintro (h|h) <;> exact h.1
  · intro hz
    rcases le_total z.2 0 with h|h
    · left
      exact ⟨hz,by simpa [closedHalfEdge,sheetSign] using h⟩
    · right
      exact ⟨hz,by simpa [closedHalfEdge,sheetSign] using h⟩

private theorem actual_closed_half_edge_disjoint_ae (B : Set (ℝ×ℝ)) :
    AEDisjoint (volume : Measure (ℝ×ℝ)) (B∩closedHalfEdge false) (B∩closedHalfEdge true) := by
  apply measure_mono_null _ actual_unfolded_edge_line_area_zero
  intro z hz
  have h₁ : z.2≤0 := by simpa [closedHalfEdge,sheetSign] using hz.1.2
  have h₂ : 0≤z.2 := by simpa [closedHalfEdge,sheetSign] using hz.2.2
  exact le_antisymm h₁ h₂

private theorem cap_edge_region_no_mass
    (axis side : Bool) (B : Set (ℝ×ℝ)) (hB : MeasurableSet B) (v : Bool×Bool) :
    (concreteCapQuietArea v).restrict (quietEdgeRegion axis side B)=0 := by
  ext1 U hU
  have hi := hU.inter (quietEdgeRegion_measurable axis side hB)
  have hpre : capCartesianToScreen v ⁻¹' (U∩quietEdgeRegion axis side B)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hgt : resolvedCutoffSquare<actual_corner_dist_sq 8 8 v.1 v.2 (capCartesianToScreen v z) :=
      mem_iInter.mp hz.2.2.2 v
    have hle : actual_corner_dist_sq 8 8 v.1 v.2 (capCartesianToScreen v z)≤resolvedCutoffSquare :=
      actual_cartesian_cap_lands_in_its_patch v z
    exact hgt.not_ge hle
  rw [Measure.restrict_apply hU,concreteCapQuietArea,Measure.map_apply
    (actual_cap_cartesian_to_screen_continuous v).measurable hi,hpre,measure_empty]
  rfl

theorem actual_edge_half_sheet_restricted_area
    (axis side sheet : Bool) {B : Set (ℝ×ℝ)} (hB : MeasurableSet B)
    (hS : B⊆safeEdgeDomain axis side) :
    (concreteFlatQuietArea sheet).restrict (quietEdgeRegion axis side B)=
      (volume.restrict (B∩closedHalfEdge sheet)).map (edgeIntoQuiet axis side) := by
  have hR := quietEdgeRegion_measurable axis side hB
  have hm := (actual_concrete_flat_sheet_continuous sheet).measurable
  rw [concreteFlatQuietArea,Measure.restrict_map hm hR,Measure.restrict_restrict (hm hR),
    original_edge_half_measure_preimage axis side sheet hS]
  have hM := (actual_edge_native_preserves_volume axis side sheet).restrict_image_emb
    (edgeNativeHomeomorph axis side sheet).toMeasurableEquiv.measurableEmbedding
    (B∩closedHalfEdge sheet)
  rw [←hM.map_eq,Measure.map_map hm hM.measurable]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (μ:=volume) (hB.inter (closedHalfEdge_measurable sheet))] with z hz
  exact (edgeIntoQuiet_on_half axis side sheet z hz.2).symm

theorem actual_quiet_edge_restrict_cartesian_pushforward
    (axis side : Bool) {B : Set (ℝ×ℝ)} (hB : MeasurableSet B)
    (hS : B⊆safeEdgeDomain axis side) :
    actualFourCoreQuietArea.restrict (quietEdgeRegion axis side B)=
      (volume.restrict B).map (edgeIntoQuiet axis side) := by
  let R := quietEdgeRegion axis side B
  have hR := quietEdgeRegion_measurable axis side hB
  have hsplit : actualFourCoreQuietArea.restrict R=
      (concreteFlatQuietArea false).restrict R+(concreteFlatQuietArea true).restrict R := by
    ext1 U hU
    rw [Measure.restrict_apply hU,actualFourCoreQuietArea,add_apply,
      Measure.sum_apply _ (hU.inter hR),Measure.sum_apply _ (hU.inter hR),
      tsum_fintype,tsum_fintype,add_apply,Measure.restrict_apply hU,Measure.restrict_apply hU]
    have hC (v : Bool×Bool) : concreteCapQuietArea v (U∩quietEdgeRegion axis side B)=0 := by
      rw [←Measure.restrict_apply hU,cap_edge_region_no_mass axis side B hB v]
      rfl
    simp only [hC,Finset.sum_const_zero,zero_add,Fintype.sum_bool]
    exact add_comm _ _
  rw [hsplit,actual_edge_half_sheet_restricted_area axis side false hB hS,
    actual_edge_half_sheet_restricted_area axis side true hB hS,
    ←Measure.map_add _ _ (edgeIntoQuiet_continuous axis side).measurable,
    ←Measure.restrict_union₀ (actual_closed_half_edge_disjoint_ae B)
      ((hB.inter (closedHalfEdge_measurable true)).nullMeasurableSet),
    actual_closed_half_edge_cover B]

theorem actual_quiet_edge_integral_transport
    (axis side : Bool) {B : Set (ℝ×ℝ)} (hB : MeasurableSet B)
    (hS : B⊆safeEdgeDomain axis side)
    (H : FourCoreScreen→ℝ) (hH : Measurable H) :
    (∫ p in quietEdgeRegion axis side B,H p ∂actualFourCoreQuietArea)=
      (∫ z in B,H (edgeIntoQuiet axis side z)) := by
  rw [actual_quiet_edge_restrict_cartesian_pushforward axis side hB hS,
    integral_map_of_stronglyMeasurable (edgeIntoQuiet_continuous axis side).measurable
      hH.stronglyMeasurable]

#print axioms actual_edge_native_preserves_volume
#print axioms actual_unfolded_edge_line_area_zero
#print axioms actual_edge_half_sheet_restricted_area
#print axioms actual_quiet_edge_restrict_cartesian_pushforward
#print axioms actual_quiet_edge_integral_transport
end SAQG.Full.Gravity.ProductScreen.EdgeChart
