import Gravity.Section27ConcreteCoreReadout
import Gravity.Section27CapCollar

/-! A genuine open old-coordinate annulus of the actual doubled rectangle
crosses the cutoff circle of one replaced cap. Nested old charts have
identical planar coordinates, and the chart agrees on its cap portion with
the actual rounded cap weld. The outside expression is the true signed
square of the original sheet position. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Set Topology
namespace SAQG.Full.Gravity.ProductScreen

theorem actual_old_corner_chart_on_sheet {a b R : ℝ}
    (ha : 0<a) (hb : 0<b) (hR : 0≤R) (hA : R≤a^2) (hB : R≤b^2)
    (s t m : Bool) (z : Rect a b)
    (hz : actual_corner_dist_sq a b s t (Quotient.mk (rectangleSeam a b) (m,z))≤R) :
    (original_corner_patch_to_disk ha hb hR hA hB s t
      ⟨Quotient.mk (rectangleSeam a b) (m,z),hz⟩).val =
      rawCornerSquare m (rectangleToCorner s t z) := by
  have h₀ : 0≤(rectangleToCorner s t z).1 := by
    have hx := z.1.property
    cases s <;> simp [rectangleToCorner,sheetSign] <;> linarith only [hx.1,hx.2]
  have h₁ : 0≤(rectangleToCorner s t z).2 := by
    have hy := z.2.property
    cases t <;> simp [rectangleToCorner,sheetSign] <;> linarith only [hy.1,hy.2]
  let Z : QuarterDisc R := ⟨rectangleToCorner s t z,h₀,h₁,hz⟩
  let q : FoldedCorner R := Quotient.mk (cornerSeam R) (m,Z)
  have he : placeCornerPoint ha hb hA hB s t Z=z := by
    apply Prod.ext
    · apply Subtype.ext
      cases s <;> simp [Z,placeCornerPoint,rectangleToCorner,sheetSign] <;> ring
    · apply Subtype.ext
      cases t <;> simp [Z,placeCornerPoint,rectangleToCorner,sheetSign] <;> ring
  have hp : actualPlaceCorner ha hb hA hB s t q =
      ⟨Quotient.mk (rectangleSeam a b) (m,z),hz⟩ := by
    apply Subtype.ext
    change Quotient.mk (rectangleSeam a b) (m,placeCornerPoint ha hb hA hB s t Z)=_
    rw [he]
  have hc :
      original_corner_patch_to_disk ha hb hR hA hB s t
        (actualPlaceCorner ha hb hA hB s t q) = actualCornerSquare hR q := by
    let E := Equiv.ofBijective (actualPlaceCorner ha hb hA hB s t)
      (actualPlaceCorner_bijective ha hb hA hB s t)
    change (actual_folded_corner_disk_homeomorphism hR) (E.symm (E q)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [←hp,hc]
  rfl

theorem actual_nested_old_corner_chart_coordinates {a b R S : ℝ}
    (ha : 0<a) (hb : 0<b) (hR : 0≤R) (hrA : R≤a^2) (hrB : R≤b^2)
    (hS : 0≤S) (hsA : S≤a^2) (hsB : S≤b^2)
    (s t : Bool) (p : DoubleRect a b)
    (hpR : actual_corner_dist_sq a b s t p≤R) (hpS : actual_corner_dist_sq a b s t p≤S) :
    (original_corner_patch_to_disk ha hb hR hrA hrB s t ⟨p,hpR⟩).val =
      (original_corner_patch_to_disk ha hb hS hsA hsB s t ⟨p,hpS⟩).val := by
  revert hpR hpS
  refine Quotient.inductionOn p ?_
  rintro ⟨m,z⟩ hpR hpS
  rw [actual_old_corner_chart_on_sheet,actual_old_corner_chart_on_sheet]

def weldAnnulusLower : ℝ := (concreteWeldRadius 3)^2

def weldAnnulusUpper : ℝ := (concreteWeldRadius (9/2))^2

private theorem weld_radius_nonneg (r : ℝ) (hr : 0≤r) : 0≤concreteWeldRadius r := by
  have h := concreteWeldRadius_increasing.monotone hr
  rwa [concreteWeldRadius_interior 0 (by norm_num)] at h

theorem actual_weld_annulus_upper_fits_sheet :
    weldAnnulusUpper<(8:ℝ)^2 := by
  unfold weldAnnulusUpper
  have h : concreteWeldRadius (9/2)<8 := by
    rw [concreteWeldRadius_collar _ (by norm_num)]
    linarith only [concreteWeldIntercept_bounds.2]
  exact (sq_lt_sq₀ (weld_radius_nonneg _ (by norm_num)) (by norm_num)).2 h

theorem actual_cutoff_strictly_in_weld_annulus :
    weldAnnulusLower<resolvedCutoffSquare ∧ resolvedCutoffSquare<weldAnnulusUpper := by
  unfold weldAnnulusLower weldAnnulusUpper resolvedCutoffSquare
  exact ⟨(sq_lt_sq₀ (weld_radius_nonneg _ (by norm_num))
    (weld_radius_nonneg _ (by norm_num))).2 (concreteWeldRadius_increasing (by norm_num : (3:ℝ)<4)),
    (sq_lt_sq₀ (weld_radius_nonneg _ (by norm_num))
      (weld_radius_nonneg _ (by norm_num))).2 (concreteWeldRadius_increasing
        (by norm_num : (4:ℝ)<9/2))⟩

def ActualWeldOpen (v : Bool×Bool) : Set FourCoreScreen :=
  {p | actual_corner_dist_sq 8 8 v.1 v.2 p∈Ioo weldAnnulusLower weldAnnulusUpper}

def OldWeldAnnulus : Set (ℝ×ℝ) :=
  {Z | cornerRad Z∈Ioo weldAnnulusLower weldAnnulusUpper}

theorem actual_weld_open_is_open (v : Bool×Bool) : IsOpen (ActualWeldOpen v) :=
  isOpen_Ioo.preimage (actual_corner_dist_sq_continuous 8 8 v.1 v.2)

theorem actual_old_weld_annulus_is_open : IsOpen OldWeldAnnulus := by
  apply isOpen_Ioo.preimage
  unfold cornerRad cornerNormSq
  fun_prop

theorem actual_cutoff_point_in_weld_open (v : Bool×Bool) (p : FourCoreScreen)
    (h : actual_corner_dist_sq 8 8 v.1 v.2 p=resolvedCutoffSquare) : p∈ActualWeldOpen v := by
  change actual_corner_dist_sq 8 8 v.1 v.2 p∈Ioo weldAnnulusLower weldAnnulusUpper
  rw [h]
  exact actual_cutoff_strictly_in_weld_annulus

def extendedOldCornerChart (v : Bool×Bool) :
    {p : FourCoreScreen // actual_corner_dist_sq 8 8 v.1 v.2 p≤weldAnnulusUpper} ≃ₜ
      CornerDisc weldAnnulusUpper :=
  original_corner_patch_to_disk (by norm_num) (by norm_num) (sq_nonneg _)
    actual_weld_annulus_upper_fits_sheet.le actual_weld_annulus_upper_fits_sheet.le v.1 v.2

theorem actual_extended_old_chart_radius (v : Bool×Bool)
    (p : {p : FourCoreScreen // actual_corner_dist_sq 8 8 v.1 v.2 p≤weldAnnulusUpper}) :
    cornerRad (extendedOldCornerChart v p).val = actual_corner_dist_sq 8 8 v.1 v.2 p.val :=
  actual_old_corner_chart_radius (by norm_num) (by norm_num) (sq_nonneg _)
    actual_weld_annulus_upper_fits_sheet.le actual_weld_annulus_upper_fits_sheet.le v.1 v.2 p

def intoExtendedCorner (v : Bool×Bool) (p : ActualWeldOpen v) :
    {p : FourCoreScreen // actual_corner_dist_sq 8 8 v.1 v.2 p≤weldAnnulusUpper} :=
  ⟨p.val,(show actual_corner_dist_sq 8 8 v.1 v.2 p.val∈Ioo _ _ from p.property).2.le⟩

def intoExtendedCornerDisk (Z : OldWeldAnnulus) : CornerDisc weldAnnulusUpper :=
  ⟨Z.val,by
    have h := (show cornerRad Z.val∈Ioo _ _ from Z.property).2.le
    have hS : (Real.sqrt (cornerNormSq Z.val))^2≤weldAnnulusUpper^2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg (cornerNormSq Z.val)) h 2
    simpa only [Real.sq_sqrt (show 0≤cornerNormSq Z.val from
      add_nonneg (sq_nonneg _) (sq_nonneg _))] using hS⟩

def actualWeldToOld (v : Bool×Bool) (p : ActualWeldOpen v) : OldWeldAnnulus :=
  ⟨(extendedOldCornerChart v (intoExtendedCorner v p)).val,by
    change cornerRad (extendedOldCornerChart v (intoExtendedCorner v p)).val∈Ioo weldAnnulusLower weldAnnulusUpper
    rw [actual_extended_old_chart_radius]
    exact p.property⟩

def actualOldToWeld (v : Bool×Bool) (Z : OldWeldAnnulus) : ActualWeldOpen v :=
  ⟨((extendedOldCornerChart v).symm (intoExtendedCornerDisk Z)).val,by
    have h := actual_extended_old_chart_radius v ((extendedOldCornerChart v).symm (intoExtendedCornerDisk Z))
    rw [Homeomorph.apply_symm_apply] at h
    change actual_corner_dist_sq 8 8 v.1 v.2
      ((extendedOldCornerChart v).symm (intoExtendedCornerDisk Z)).val∈Ioo weldAnnulusLower weldAnnulusUpper
    rw [←h]
    exact Z.property⟩

def actual_weld_annulus_chart (v : Bool×Bool) : (ActualWeldOpen v) ≃ₜ OldWeldAnnulus where
  toFun := actualWeldToOld v
  invFun := actualOldToWeld v
  left_inv := by
    intro p
    apply Subtype.ext
    change ((extendedOldCornerChart v).symm
      (extendedOldCornerChart v (intoExtendedCorner v p))).val=p.val
    rw [Homeomorph.symm_apply_apply]
    rfl
  right_inv := by
    intro Z
    apply Subtype.ext
    change (extendedOldCornerChart v
      ((extendedOldCornerChart v).symm (intoExtendedCornerDisk Z))).val=Z.val
    rw [Homeomorph.apply_symm_apply]
    rfl
  continuous_toFun := by
    have h : Continuous (intoExtendedCorner v) := continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp ((extendedOldCornerChart v).continuous.comp h)).subtype_mk _
  continuous_invFun := by
    have h : Continuous intoExtendedCornerDisk := continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp ((extendedOldCornerChart v).symm.continuous.comp h)).subtype_mk _

theorem actual_weld_chart_agrees_with_native_cap
    (v : Bool×Bool) (p : ActualWeldOpen v)
    (hc : actual_corner_dist_sq 8 8 v.1 v.2 p.val≤resolvedCutoffSquare) :
    (actual_weld_annulus_chart v p).val =
      actual_cap_disk_weld ((actual_four_core_screen_chart v.1 v.2) ⟨p.val,hc⟩).val := by
  have hFit : resolvedCutoffSquare≤(8:ℝ)^2 :=
    (actual_cutoff_strictly_in_weld_annulus.2.trans actual_weld_annulus_upper_fits_sheet).le
  let E := original_corner_patch_to_disk (a:=8) (b:=8) (R:=resolvedCutoffSquare)
    (by norm_num) (by norm_num) (sq_nonneg _) hFit hFit v.1 v.2
  have hE : actual_four_core_screen_chart v.1 v.2=E.trans actual_cap_disk_to_old_corner_homeomorphism.symm := rfl
  have hNative :
      actual_cap_disk_to_old_corner_homeomorphism ((actual_four_core_screen_chart v.1 v.2)
        ⟨p.val,hc⟩)=E ⟨p.val,hc⟩ := by
    rw [hE]
    exact actual_cap_disk_to_old_corner_homeomorphism.apply_symm_apply _
  change (extendedOldCornerChart v (intoExtendedCorner v p)).val =
    (actual_cap_disk_to_old_corner_homeomorphism ((actual_four_core_screen_chart v.1 v.2) ⟨p.val,hc⟩)).val
  rw [hNative]
  exact actual_nested_old_corner_chart_coordinates (by norm_num) (by norm_num) (sq_nonneg _)
    actual_weld_annulus_upper_fits_sheet.le actual_weld_annulus_upper_fits_sheet.le
    (sq_nonneg _) hFit hFit v.1 v.2 p.val (intoExtendedCorner v p).property hc

#print axioms actual_old_corner_chart_on_sheet
#print axioms actual_nested_old_corner_chart_coordinates
#print axioms actual_cutoff_point_in_weld_open
#print axioms actual_weld_annulus_chart
#print axioms actual_weld_chart_agrees_with_native_cap
end SAQG.Full.Gravity.ProductScreen
