import Gravity.Section27WeldFlatArea
import Gravity.Section27WeldBoundaryMeasure
import Gravity.Section27WeldMetric
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Actual quiet dA across one of the circular cap/exterior welds. The two
original signed sheet images cover the exterior half of the annulus and
only overlap on the old chart's area-zero horizontal axis. Their area
density and the cap's area density are the same conformal weight. The
other three physical caps are disjoint. The resulting formula concerns
the measured original quotient, not an auxiliary model measure. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
open Set Topology MeasureTheory
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen

local instance weldQuietAreaBorelMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance weldQuietAreaBorelSpace : BorelSpace FourCoreScreen := ⟨rfl⟩

def OldOuterWeldBand : Set (ℝ×ℝ) :=
  {Z | cornerRad Z∈Ioo resolvedCutoffSquare weldAnnulusUpper}

def ActualWeldOldArea : Measure (ℝ×ℝ) :=
  (volume.restrict OldWeldAnnulus).withDensity (fun Z=>ENNReal.ofReal (oldWeldChartWeight Z))

theorem actual_old_outer_band_measurable : MeasurableSet OldOuterWeldBand :=
  actual_corner_radius_continuous.measurable measurableSet_Ioo

theorem actual_weld_old_chart_radius_of_point (v : Bool×Bool) (p : ActualWeldOpen v) :
    cornerRad (actual_weld_annulus_chart v p).val =
       actual_corner_dist_sq 8 8 v.1 v.2 p.val :=
  actual_extended_old_chart_radius v (intoExtendedCorner v p)

theorem actual_other_cap_disjoint_from_this_open_weld {v w : Bool×Bool} (h : w≠v) :
    Disjoint (actualQuietCapPatch w) (ActualWeldOpen v) := by
  have hDiff : w.1≠v.1 ∨ w.2≠v.2 := by
    by_contra! hn
    exact h (Prod.ext hn.1 hn.2)
  have hd := actual_distinct_rectangle_core_patches_disjoint (a:=8) (b:=8)
    (R:=weldAnnulusUpper) (by norm_num) (by norm_num)
    actual_weld_annulus_upper_fits_sheet actual_weld_annulus_upper_fits_sheet
    w.1 w.2 v.1 v.2 hDiff
  exact Set.disjoint_left.mpr (fun _ hp hq =>
    Set.disjoint_left.mp hd ((show actual_corner_dist_sq 8 8 w.1 w.2 _≤resolvedCutoffSquare from hp).trans
      actual_cutoff_strictly_in_weld_annulus.2.le) hq.2.le)

theorem actual_old_flat_weld_image_subset_outer (v : Bool×Bool) (s : Bool) :
    OldFlatWeldImage v s⊆OldOuterWeldBand := by
  rintro Z ⟨z,hz,rfl⟩
  let p : ActualWeldOpen v := ⟨concreteFlatSheet s z,hz.2⟩
  have hcoord := actual_flat_weld_old_coords_eq_chart v s z hz.1.1 hz.2
  change cornerRad (concreteFlatToWeldOld v s z)∈Ioo resolvedCutoffSquare weldAnnulusUpper
  rw [←hcoord,actual_weld_old_chart_radius_of_point]
  exact ⟨mem_iInter.mp hz.1.2 v,hz.2.2⟩

theorem actual_two_flat_weld_images_cover_outer (v : Bool×Bool) :
    OldFlatWeldImage v true ∪ OldFlatWeldImage v false=OldOuterWeldBand := by
  apply Set.Subset.antisymm
  · exact Set.union_subset (actual_old_flat_weld_image_subset_outer v true)
      (actual_old_flat_weld_image_subset_outer v false)
  · intro Z hZ
    let Z' : OldWeldAnnulus :=
      ⟨Z,⟨actual_cutoff_strictly_in_weld_annulus.1.trans hZ.1,hZ.2⟩⟩
    let p := (actual_weld_annulus_chart v).symm Z'
    have hp : actual_corner_dist_sq 8 8 v.1 v.2 p.val=cornerRad Z := by
      rw [←actual_weld_old_chart_radius_of_point v p]
      change cornerRad ((actual_weld_annulus_chart v) ((actual_weld_annulus_chart v).symm Z')).val=_
      rw [Homeomorph.apply_symm_apply]
    have hNo (w : Bool×Bool) : p.val∉actualQuietCapPatch w := by
      by_cases h : w=v
      · subst w
        change ¬actual_corner_dist_sq 8 8 v.1 v.2 p.val≤resolvedCutoffSquare
        rw [hp]
        exact hZ.1.not_ge
      · exact fun hw=>Set.disjoint_left.mp (actual_other_cap_disjoint_from_this_open_weld h) hw p.property
    obtain ⟨⟨side,x⟩,he⟩ := Quotient.exists_rep p.val
    let z : ℝ×ℝ := (x.1.val,x.2.val)
    have hz : z∈flatAreaBox := ⟨x.1.property,x.2.property⟩
    have hRep : concreteFlatSheet side z=p.val :=
      (native_flat_sheet_own_registered_rep side x).trans he
    have hW : concreteFlatSheet side z∈ActualWeldOpen v := hRep.symm ▸ p.property
    have hBand : z∈FlatWeldNativeBand v side := by
      refine ⟨⟨hz,mem_iInter.mpr ?_⟩,hW⟩
      intro w
      change resolvedCutoffSquare<actual_corner_dist_sq 8 8 w.1 w.2 (concreteFlatSheet side z)
      rw [hRep]
      exact lt_of_not_ge (hNo w)
    have hCoord := actual_flat_weld_old_coords_eq_chart v side z hz hW
    have heq : (⟨concreteFlatSheet side z,hW⟩ : ActualWeldOpen v)=p := Subtype.ext hRep
    rw [heq] at hCoord
    change ((actual_weld_annulus_chart v) ((actual_weld_annulus_chart v).symm Z')).val=
      concreteFlatToWeldOld v side z at hCoord
    rw [Homeomorph.apply_symm_apply] at hCoord
    have hI : Z∈OldFlatWeldImage v side := ⟨z,hBand,hCoord.symm⟩
    cases side
    · exact Or.inr hI
    · exact Or.inl hI

theorem actual_old_flat_images_overlap_only_axis (v : Bool×Bool) :
    OldFlatWeldImage v true ∩ OldFlatWeldImage v false ⊆ {Z | (Z : ℝ×ℝ).2=0} := by
  rintro Z ⟨⟨z,hz,hx⟩,⟨w,hw,hy⟩⟩
  have hn := actual_registered_inside_box_nonnegative v (z:=z) hz.1.1
  have hm := actual_registered_inside_box_nonnegative v (z:=w) hw.1.1
  have hZ0 : 0≤(concreteFlatToWeldOld v true z).2 := by
    change 0≤sheetSign true*(2*(registeredCornerAffine v z).1*(registeredCornerAffine v z).2)
    simp only [sheetSign,ite_true,one_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) hn.1) hn.2
  have hZ1 : (concreteFlatToWeldOld v false w).2≤0 := by
    change sheetSign false*(2*(registeredCornerAffine v w).1*(registeredCornerAffine v w).2)≤0
    simp only [sheetSign,Bool.false_eq_true,ite_false,neg_one_mul]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hm.1) hm.2)
  change Z.2=0
  rw [hx] at hZ0
  rw [hy] at hZ1
  exact le_antisymm hZ1 hZ0

theorem actual_old_flat_images_overlap_volume_zero (v : Bool×Bool) :
    (volume : Measure (ℝ×ℝ)) (OldFlatWeldImage v true∩OldFlatWeldImage v false)=0 := by
  have hAxis : (volume : Measure (ℝ×ℝ)) {Z | (Z : ℝ×ℝ).2=0}=0 := by
    have he : {Z : ℝ×ℝ | Z.2=0} = univ ×ˢ ({0} : Set ℝ) := by
      ext Z
      simp
    rw [he]
    change ((volume : Measure ℝ).prod volume) (univ ×ˢ ({0} : Set ℝ))=0
    rw [Measure.prod_prod,measure_singleton,mul_zero]
  exact le_antisymm ((measure_mono (actual_old_flat_images_overlap_only_axis v)).trans_eq hAxis) bot_le

theorem actual_old_flat_weld_image_measurable (v : Bool×Bool) (s : Bool) :
    MeasurableSet (OldFlatWeldImage v s) :=
  (actual_flat_weld_native_band_measurable v s).image_of_measurable_injOn
    ((continuous_iff_continuousAt.mpr (fun z=>
      (actual_concrete_flat_to_weld_old_hasFDerivAt v s z).continuousAt)).measurable)
    ((actual_concrete_flat_to_weld_old_injOn_box v s).mono (fun _ hz=>hz.1.1))

theorem actual_inner_outer_weld_annulus_partition :
    OldInnerWeldBand ∪ OldOuterWeldBand=OldWeldAnnulus ∧
      Disjoint OldInnerWeldBand OldOuterWeldBand := by
  refine ⟨?_,?_⟩
  · ext Z
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans_lt actual_cutoff_strictly_in_weld_annulus.2⟩
      · exact ⟨actual_cutoff_strictly_in_weld_annulus.1.trans h.1,h.2⟩
    · intro h
      by_cases he : cornerRad Z≤resolvedCutoffSquare
      · exact Or.inl ⟨h.1,he⟩
      · exact Or.inr ⟨lt_of_not_ge he,h.2⟩
  · exact Set.disjoint_left.mpr (fun _ h1 h2=>h2.1.not_ge h1.2)

theorem actual_old_weld_area_is_cap_plus_two_flat (v : Bool×Bool) :
    ActualWeldOldArea=OldInnerWeldArea+OldFlatWeldArea v true+OldFlatWeldArea v false := by
  have hu := (volume : Measure (ℝ×ℝ)).restrict_union_add_inter (OldFlatWeldImage v true)
      (actual_old_flat_weld_image_measurable v false)
  rw [Measure.restrict_zero_set (actual_old_flat_images_overlap_volume_zero v),add_zero,
    actual_two_flat_weld_images_cover_outer v] at hu
  have hWhole := Measure.restrict_union (μ:=(volume : Measure (ℝ×ℝ)))
    actual_inner_outer_weld_annulus_partition.2 actual_old_outer_band_measurable
  rw [actual_inner_outer_weld_annulus_partition.1,hu] at hWhole
  unfold ActualWeldOldArea OldInnerWeldArea OldFlatWeldArea
  rw [hWhole,withDensity_add_measure,withDensity_add_measure,add_assoc]

theorem actual_other_cap_contributes_zero_in_old_weld (v w : Bool×Bool)
    (h : w≠v) {B : Set (ℝ×ℝ)} (hB : MeasurableSet B) :
    concreteCapQuietArea w (actualWeldOldRegion v B)=0 := by
  rw [concreteCapQuietArea,Measure.map_apply (actual_cap_cartesian_to_screen_continuous w).measurable
    (actual_weld_old_region_measurable v hB)]
  have hEmpty : capCartesianToScreen w ⁻¹' actualWeldOldRegion v B=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨p,_,he⟩ := hz
    have hp : capCartesianToScreen w z∈ActualWeldOpen v := he ▸ p.property
    exact Set.disjoint_left.mp (actual_other_cap_disjoint_from_this_open_weld h)
      (actual_cartesian_cap_lands_in_its_patch w z) hp
  rw [hEmpty,measure_empty]

theorem original_actual_circular_weld_quiet_area_transport (v : Bool×Bool)
    {B : Set (ℝ×ℝ)} (hB : MeasurableSet B) :
    actualFourCoreQuietArea (actualWeldOldRegion v B)=ActualWeldOldArea B := by
  have hR := actual_weld_old_region_measurable v hB
  have hcap : (∑ w : Bool×Bool, concreteCapQuietArea w (actualWeldOldRegion v B)) =
      concreteCapQuietArea v (actualWeldOldRegion v B) := by
    exact Finset.sum_eq_single v (fun w _ hw=>actual_other_cap_contributes_zero_in_old_weld v w hw hB)
      (fun hn=>False.elim (hn (Finset.mem_univ v)))
  rw [actualFourCoreQuietArea,Measure.add_apply,Measure.sum_apply _ hR,Measure.sum_apply _ hR,
    tsum_fintype,tsum_fintype,hcap,Fintype.sum_bool,actual_quiet_cap_contribution_in_old_weld_chart v hB,
    actual_quiet_flat_contribution_in_old_weld_chart v _ hB,
    actual_quiet_flat_contribution_in_old_weld_chart v _ hB,
    actual_old_weld_area_is_cap_plus_two_flat v,Measure.add_apply,Measure.add_apply,add_assoc]

#print axioms actual_two_flat_weld_images_cover_outer
#print axioms actual_old_flat_images_overlap_volume_zero
#print axioms actual_old_weld_area_is_cap_plus_two_flat
#print axioms original_actual_circular_weld_quiet_area_transport
end SAQG.Full.Gravity.ProductScreen
