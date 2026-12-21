import Gravity.Section27QuietAreaCap
import Gravity.Section27AtlasCover

/-! The original quiet-area measure restricts to ordinary Cartesian volume
on the selected exterior sheet. A strict sheet-sign condition excludes
the opposite sheet and the identified edge; no flat continuation
through a cap collar or a two-sheet seam is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen.LocalPoincare

local instance : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance : BorelSpace FourCoreScreen := ⟨rfl⟩

def actualFlatCoords (p : FourCoreScreen) : ℝ×ℝ :=
  (8*(specimenRoof p).val.1,8*(specimenRoof p).val.2.1)

private def flatRoofZ (p : FourCoreScreen) : ℝ := (specimenRoof p).val.2.2

def actualFlatRegion (s : Bool) (B : Set (ℝ×ℝ)) : Set FourCoreScreen :=
  {p | 0<sheetSign s*flatRoofZ p} ∩
    (actualFlatCoords ⁻¹' B ∩ ⋂ v : Bool×Bool,
      {p | resolvedCutoffSquare<actual_corner_dist_sq 8 8 v.1 v.2 p})

def strictFlatBox : Set (ℝ×ℝ) := Ioo (-8:ℝ) 8 ×ˢ Ioo (-8:ℝ) 8

private theorem roof_continuous : Continuous specimenRoof :=
  (actual_double_rectangle_roof_homeo (a:=8) (b:=8) (by norm_num) (by norm_num)).continuous

theorem actual_flat_coords_continuous : Continuous actualFlatCoords := by
  have hv := continuous_subtypeVal.comp roof_continuous
  have hx := continuous_fst.comp hv
  have hy := continuous_fst.comp (continuous_snd.comp hv)
  exact (hx.const_mul 8).prodMk (hy.const_mul 8)

private theorem open_sheet_sign (s : Bool) : IsOpen {p | (0:ℝ)<sheetSign s*flatRoofZ p} := by
  have h : Continuous flatRoofZ :=
    continuous_snd.comp (continuous_snd.comp (continuous_subtypeVal.comp roof_continuous))
  exact isOpen_lt continuous_const (h.const_mul _)

theorem actual_flat_region_measurable
    (s : Bool) {B : Set (ℝ×ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (actualFlatRegion s B) :=
  (open_sheet_sign s).measurableSet.inter
    ((actual_flat_coords_continuous.measurable hB).inter
      (MeasurableSet.iInter (fun v => (isOpen_lt continuous_const
        (actual_corner_dist_sq_continuous 8 8 v.1 v.2)).measurableSet)))

theorem actual_flat_region_open (s : Bool) {B : Set (ℝ×ℝ)} (hB : IsOpen B) :
    IsOpen (actualFlatRegion s B) :=
  (open_sheet_sign s).inter ((hB.preimage actual_flat_coords_continuous).inter
    (isOpen_iInter_of_finite (fun v => isOpen_lt continuous_const
      (actual_corner_dist_sq_continuous 8 8 v.1 v.2))))

private theorem flat_sheet_unclamp (s : Bool) (z : ℝ×ℝ) (hz : z∈flatAreaBox) :
    let q : Rect 8 8 := (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩)
    concreteFlatSheet s z = Quotient.mk (rectangleSeam 8 8) (s,q) := by
  dsimp only
  unfold concreteFlatSheet
  apply Quotient.sound
  refine ⟨Prod.ext (Subtype.ext ?_) (Subtype.ext ?_),Or.inl rfl⟩
  · change max (-8:ℝ) (min 8 z.1)=z.1
    rw [min_eq_right hz.1.2,max_eq_right hz.1.1]
  · change max (-8:ℝ) (min 8 z.2)=z.2
    rw [min_eq_right hz.2.2,max_eq_right hz.2.1]

private theorem flat_sheet_native_roof (s : Bool) (z : ℝ×ℝ) (hz : z∈flatAreaBox) :
    (specimenRoof (concreteFlatSheet s z)).val=
      (z.1/8,(z.2/8,sheetSign s*(1-boxRadius (z.1/8) (z.2/8)))) := by
  rw [flat_sheet_unclamp s z hz]
  rfl

theorem actual_flat_coords_roundtrip (s : Bool) (z : ℝ×ℝ) (hz : z∈flatAreaBox) :
    actualFlatCoords (concreteFlatSheet s z)=z := by
  unfold actualFlatCoords
  rw [flat_sheet_native_roof s z hz]
  ext <;> dsimp <;> ring

private theorem sheet_box_rad_le (z : ℝ×ℝ) (hz : z∈flatAreaBox) :
    boxRadius (z.1/8) (z.2/8)≤1 := by
  let q : Rect 8 8 := (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩)
  exact rect_radius_le_one (by norm_num) (by norm_num) q

private theorem sheet_box_rad_lt (z : ℝ×ℝ) (hz : z∈strictFlatBox) :
    boxRadius (z.1/8) (z.2/8)<1 := by
  unfold boxRadius
  have hx := abs_lt.mpr hz.1
  have hy := abs_lt.mpr hz.2
  rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
  exact max_lt (by linarith only [hx]) (by linarith only [hy])

private theorem actual_flat_opposite_not_selected
    (s t : Bool) (hz : s≠t) (z : ℝ×ℝ) (hZ : z∈flatAreaBox) :
    ¬0<sheetSign s*flatRoofZ (concreteFlatSheet t z) := by
  unfold flatRoofZ
  rw [flat_sheet_native_roof t z hZ]
  have hR := sheet_box_rad_le z hZ
  cases s <;> cases t <;> simp_all [sheetSign]

theorem actual_flat_region_preimage_on_own_sheet
    (s : Bool) {B : Set (ℝ×ℝ)}
    (hsub : B⊆flatAreaExterior s∩strictFlatBox) :
    (concreteFlatSheet s ⁻¹' actualFlatRegion s B)∩flatAreaExterior s=B := by
  ext z
  constructor
  · rintro ⟨⟨_,hz,_⟩,he⟩
    change actualFlatCoords (concreteFlatSheet s z)∈B at hz
    rw [actual_flat_coords_roundtrip s z he.1] at hz
    exact hz
  · intro hz
    obtain ⟨he,hstrict⟩ := hsub hz
    refine ⟨⟨?_,?_,?_⟩,he⟩
    · change 0<sheetSign s*flatRoofZ (concreteFlatSheet s z)
      unfold flatRoofZ
      rw [flat_sheet_native_roof s z he.1]
      have hR := sheet_box_rad_lt z hstrict
      cases s <;> simp [sheetSign] <;> linarith only [hR]
    · change actualFlatCoords (concreteFlatSheet s z)∈B
      rwa [actual_flat_coords_roundtrip s z he.1]
    · exact mem_iInter.mpr (fun v => mem_iInter.mp he.2 v)

private theorem actual_flat_region_selected_measure
    (s : Bool) {B : Set (ℝ×ℝ)} {U : Set FourCoreScreen} (hU : MeasurableSet U)
    (hsub : U⊆actualFlatRegion s B) :
    actualFourCoreQuietArea U=concreteFlatQuietArea s U := by
  have hcap (v : Bool×Bool) : concreteCapQuietArea v U=0 := by
    have he : capCartesianToScreen v ⁻¹' U=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hcomp : resolvedCutoffSquare<actual_corner_dist_sq 8 8 v.1 v.2
          (capCartesianToScreen v z) := mem_iInter.mp ((hsub hz).2.2) v
      have hle : actual_corner_dist_sq 8 8 v.1 v.2 (capCartesianToScreen v z)≤resolvedCutoffSquare :=
        actual_cartesian_cap_lands_in_its_patch v z
      exact hcomp.not_ge hle
    rw [concreteCapQuietArea,Measure.map_apply
      (actual_cap_cartesian_to_screen_continuous v).measurable hU,he,measure_empty]
  have hflat (t : Bool) (ht : t≠s) : concreteFlatQuietArea t U=0 := by
    have hm := (actual_concrete_flat_sheet_continuous t).measurable
    rw [concreteFlatQuietArea,Measure.map_apply hm hU,Measure.restrict_apply (hm hU)]
    have h0 : concreteFlatSheet t ⁻¹' U∩flatAreaExterior t=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz,he⟩
      exact actual_flat_opposite_not_selected s t ht.symm z he.1 (hsub hz).1
    rw [h0,measure_empty]
  rw [actualFourCoreQuietArea,add_apply,Measure.sum_apply _ hU,
    Measure.sum_apply _ hU,tsum_fintype,tsum_fintype]
  simp only [hcap,Finset.sum_const_zero,zero_add]
  exact Finset.sum_eq_single s (fun t _ hne=>hflat t hne)
    (fun hn=>False.elim (hn (Finset.mem_univ s)))

theorem actual_quiet_flat_restrict_cartesian_pushforward
    (s : Bool) {B : Set (ℝ×ℝ)} (hB : MeasurableSet B)
    (hsub : B⊆flatAreaExterior s∩strictFlatBox) :
    actualFourCoreQuietArea.restrict (actualFlatRegion s B)=
      (volume.restrict B).map (concreteFlatSheet s) := by
  have hR := actual_flat_region_measurable s hB
  have hm := (actual_concrete_flat_sheet_continuous s).measurable
  have H : actualFourCoreQuietArea.restrict (actualFlatRegion s B)=
      (concreteFlatQuietArea s).restrict (actualFlatRegion s B) := by
    ext1 U hU
    rw [Measure.restrict_apply hU,Measure.restrict_apply hU]
    exact actual_flat_region_selected_measure s (hU.inter hR) inter_subset_right
  rw [H,concreteFlatQuietArea,Measure.restrict_map hm hR,
    Measure.restrict_restrict (hm hR),actual_flat_region_preimage_on_own_sheet s hsub]

theorem actual_quiet_flat_integral_transport
    (s : Bool) {B : Set (ℝ×ℝ)} (hB : MeasurableSet B)
    (hsub : B⊆flatAreaExterior s∩strictFlatBox)
    (H : FourCoreScreen→ℝ) (hH : Measurable H) :
    (∫ p in actualFlatRegion s B,H p ∂actualFourCoreQuietArea)=
      (∫ z in B,H (concreteFlatSheet s z)) := by
  rw [actual_quiet_flat_restrict_cartesian_pushforward s hB hsub,
    integral_map_of_stronglyMeasurable (actual_concrete_flat_sheet_continuous s).measurable
      hH.stronglyMeasurable]

#print axioms actual_flat_region_open
#print axioms actual_flat_coords_roundtrip
#print axioms actual_flat_region_preimage_on_own_sheet
#print axioms actual_quiet_flat_restrict_cartesian_pushforward
#print axioms actual_quiet_flat_integral_transport
end SAQG.Full.Gravity.ProductScreen.LocalPoincare
