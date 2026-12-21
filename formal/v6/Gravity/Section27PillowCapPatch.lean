import Gravity.Section27PillowCapReparam
import Gravity.Section27PillowTopologicalDescent

/-! The actual physical cap correction glued to the original screen.
It is a homeomorphism, exactly identity on the original annulus and
on other registered cores. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set Filter Function Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1200000

local instance correctedPillowT2 : T2Space FourCoreScreen :=
  (original_double_rectangle_is_sphere (a:=8) (b:=8) (by norm_num) (by norm_num)).symm.t2Space
local instance correctedPillowCompact : CompactSpace FourCoreScreen := by
  let : CompactSpace (Icc (-8:ℝ) 8) := isCompact_iff_compactSpace.mp isCompact_Icc
  infer_instance

private theorem capRadNN (z : ℝ×ℝ) : 0≤cornerRad z := Real.sqrt_nonneg _
private theorem capRadSq (z : ℝ×ℝ) : cornerRad z^2=cornerNormSq z :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
private theorem σnonneg (r : ℝ) (R : 0≤r) : 0≤concreteWeldRadius r := by
  have E := concreteWeldRadius_increasing.monotone R
  rwa [concreteWeldRadius_interior 0 (by norm_num)] at E

private theorem radialThreshold (z : ℝ×ℝ) :
    cornerRad (actualPillowCapReparam z)≤4 ↔ cornerRad z≤4 := by
  have C := isoWeldScale_pos
  rw [←actual_cap_isothermal_radius_increasing.le_iff_le,
    ←actual_cap_isothermal_chart_radius,
    actual_pillow_cap_reparam_chart_eq,corner_scale_rad _ C.le,actual_cap_disk_weld_radius,
    actual_cap_isothermal_radius_weld_collar 4 (by norm_num)]
  exact (mul_le_mul_iff_right₀ C).trans
    ((sq_le_sq₀ (σnonneg _ (capRadNN _)) (σnonneg 4 (by norm_num))).trans
      concreteWeldRadius_increasing.le_iff_le)

private def capFixDisc (z : CornerDisc 4) : CornerDisc 4 :=
  ⟨actualPillowCapReparam z.val,by
    rw [←capRadSq]
    exact (sq_le_sq₀ (capRadNN _) (by norm_num)).2
      ((radialThreshold z.val).2 ((sq_le_sq₀ (capRadNN _) (by norm_num)).1
        (by rw [capRadSq]; exact z.property)))⟩

private theorem capFixDisc_bij : Bijective capFixDisc := by
  have C := isoWeldScale_pos
  constructor
  · intro z q H
    have O := congrArg (isothermalCapChart ∘ Subtype.val) H
    change isothermalCapChart (actualPillowCapReparam z.val)=
      isothermalCapChart (actualPillowCapReparam q.val) at O
    rw [actual_pillow_cap_reparam_chart_eq,actual_pillow_cap_reparam_chart_eq] at O
    apply actual_cap_disk_weld_bijective.injective
    apply Subtype.ext
    exact Prod.ext (mul_left_cancel₀ C.ne' (congrArg Prod.fst O))
      (mul_left_cancel₀ C.ne' (congrArg Prod.snd O))
  · intro z
    let q := cornerScale isoWeldScale⁻¹ (isothermalCapChart z.val)
    have Z : cornerRad z.val≤4 := (sq_le_sq₀ (capRadNN _) (by norm_num)).1 (by
      rw [capRadSq]
      exact z.property)
    have Q : cornerRad q≤(concreteWeldRadius 4)^2 := by
      unfold q
      rw [corner_scale_rad _ (inv_nonneg.2 C.le),actual_cap_isothermal_chart_radius]
      apply (inv_mul_le_iff₀ C).2
      rw [←actual_cap_isothermal_radius_weld_collar 4 (by norm_num)]
      exact actual_cap_isothermal_radius_increasing.monotone Z
    let qd : CornerDisc ((concreteWeldRadius 4)^2) := ⟨q,by
      rw [←capRadSq]
      exact (sq_le_sq₀ (capRadNN _) (sq_nonneg _)).2 Q⟩
    obtain ⟨w,W⟩ := actual_cap_disk_weld_bijective.surjective qd
    refine ⟨w,Subtype.ext ?_⟩
    change actualPillowCapReparam w.val=z.val
    apply actual_cap_isothermal_chart_bijective.injective
    rw [actual_pillow_cap_reparam_chart_eq]
    have V : actual_cap_disk_weld w.val=q := congrArg Subtype.val W
    rw [V]
    unfold q
    apply Prod.ext <;> simp [cornerScale,mul_inv_cancel_left₀ C.ne']

private theorem capFixDisc_continuous : Continuous capFixDisc :=
  (actual_pillow_cap_reparam_continuous.comp continuous_subtypeVal).subtype_mk _

private def patchFix (w : Bool×Bool) :
    ResolvedCornerPatch w.1 w.2 → ResolvedCornerPatch w.1 w.2 :=
  (actual_four_core_screen_chart w.1 w.2).symm ∘ capFixDisc ∘
    actual_four_core_screen_chart w.1 w.2

private theorem patchFix_bij (w : Bool×Bool) : Bijective (patchFix w) := by
  unfold patchFix
  exact (actual_four_core_screen_chart w.1 w.2).symm.bijective.comp
    (capFixDisc_bij.comp (actual_four_core_screen_chart w.1 w.2).bijective)

private theorem patchFix_continuous (w : Bool×Bool) : Continuous (patchFix w) :=
  (actual_four_core_screen_chart w.1 w.2).symm.continuous.comp
    (capFixDisc_continuous.comp (actual_four_core_screen_chart w.1 w.2).continuous)

private def cornerDistance (w : Bool×Bool) : FourCoreScreen→ℝ :=
  actual_corner_dist_sq 8 8 w.1 w.2

private theorem chartRadius (w : Bool×Bool) (p : ResolvedCornerPatch w.1 w.2) :
    cornerDistance w p.val =
      (concreteWeldRadius
        (cornerRad ((actual_four_core_screen_chart w.1 w.2) p).val))^2 := by
  have H := actual_cap_chart_old_distance w ((actual_four_core_screen_chart w.1 w.2) p)
  rw [Homeomorph.symm_apply_apply] at H
  exact H

def actualPillowCorrectOneCap (w : Bool×Bool) (p : FourCoreScreen) : FourCoreScreen :=
  if h : cornerDistance w p≤resolvedCutoffSquare then (patchFix w ⟨p,h⟩).val else p

private theorem chartCorner_le (w : Bool×Bool) (p : FourCoreScreen)
    (H : cornerDistance w p≤resolvedCutoffSquare) :
    actualPillowCorrectOneCap w p=(patchFix w ⟨p,H⟩).val := by
  unfold actualPillowCorrectOneCap
  exact dite_eq_left H

theorem actual_pillow_correct_one_cap_identity_beyond_collar (w : Bool×Bool) (p : FourCoreScreen)
    (H : (concreteWeldRadius 3)^2≤cornerDistance w p) :
    actualPillowCorrectOneCap w p=p := by
  by_cases P : cornerDistance w p≤resolvedCutoffSquare
  · rw [chartCorner_le w p P]
    let x : ResolvedCornerPatch w.1 w.2 := ⟨p,P⟩
    let e := actual_four_core_screen_chart w.1 w.2
    have X : (concreteWeldRadius 3)^2≤(concreteWeldRadius (cornerRad (e x).val))^2 :=
      H.trans_eq (chartRadius w x)
    have R := concreteWeldRadius_increasing.le_iff_le.mp
      ((sq_le_sq₀ (σnonneg 3 (by norm_num)) (σnonneg _ (capRadNN _))).1 X)
    have V : capFixDisc (e x)=e x :=
      Subtype.ext (actual_pillow_cap_reparam_identity_on_collar (e x).val R)
    change (e.symm (capFixDisc (e x))).val=x.val
    rw [V,e.symm_apply_apply]
  · exact dite_eq_right P

theorem actual_pillow_correct_one_cap_continuous (w : Bool×Bool) :
    Continuous (actualPillowCorrectOneCap w) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have cd : Continuous (cornerDistance w) := actual_corner_dist_sq_continuous _ _ _ _
  by_cases P : (concreteWeldRadius 3)^2<cornerDistance w p
  · apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [cd.continuousAt (Ioi_mem_nhds P)] with q Q
    have E := actual_pillow_correct_one_cap_identity_beyond_collar w q
      (show (concreteWeldRadius 3)^2<cornerDistance w q from Q).le
    exact E
  · have T : cornerDistance w p<resolvedCutoffSquare := by
      refine (le_of_not_gt P).trans_lt ?_
      unfold resolvedCutoffSquare
      exact (sq_lt_sq₀ (σnonneg 3 (by norm_num)) (σnonneg 4 (by norm_num))).2
        (concreteWeldRadius_increasing (by norm_num))
    let S : Set FourCoreScreen := {q | cornerDistance w q≤resolvedCutoffSquare}
    have N : S∈𝓝 p := by
      filter_upwards [cd.continuousAt (Iio_mem_nhds T)] with q Q
      exact (show cornerDistance w q<resolvedCutoffSquare from Q).le
    apply ContinuousWithinAt.continuousAt _ N
    have C : Continuous (fun x : S => (patchFix w x).val) :=
      continuous_subtypeVal.comp (patchFix_continuous w)
    have E : Continuous (S.domRestrict (actualPillowCorrectOneCap w)) := by
      convert C using 1
      funext q
      exact chartCorner_le w q.val q.property
    exact (continuousOn_iff_continuous_domRestrict.2 E) p (mem_of_mem_nhds N)

theorem actual_pillow_correct_one_cap_bijective (w : Bool×Bool) :
    Bijective (actualPillowCorrectOneCap w) := by
  have B := patchFix_bij w
  constructor
  · intro p q E
    by_cases P : cornerDistance w p≤resolvedCutoffSquare
    · rw [chartCorner_le w p P] at E
      by_cases Q : cornerDistance w q≤resolvedCutoffSquare
      · rw [chartCorner_le w q Q] at E
        exact congrArg Subtype.val (B.injective (Subtype.ext E))
      · rw [show actualPillowCorrectOneCap w q=q from dite_eq_right Q] at E
        have T := (patchFix w ⟨p,P⟩).property
        rw [E] at T
        exact False.elim (Q T)
    · rw [show actualPillowCorrectOneCap w p=p from dite_eq_right P] at E
      by_cases Q : cornerDistance w q≤resolvedCutoffSquare
      · rw [chartCorner_le w q Q] at E
        have T := (patchFix w ⟨q,Q⟩).property
        rw [←E] at T
        exact False.elim (P T)
      · rw [show actualPillowCorrectOneCap w q=q from dite_eq_right Q] at E
        exact E
  · intro p
    by_cases P : cornerDistance w p≤resolvedCutoffSquare
    · obtain ⟨q,Q⟩ := B.surjective ⟨p,P⟩
      exact ⟨q.val,(chartCorner_le w q.val q.property).trans (congrArg Subtype.val Q)⟩
    · exact ⟨p,dite_eq_right P⟩

def actualPillowOneCapHomeomorph (w : Bool×Bool) : FourCoreScreen ≃ₜ FourCoreScreen :=
  let C := actual_pillow_correct_one_cap_continuous w
  (Equiv.ofBijective _ (actual_pillow_correct_one_cap_bijective w)).toHomeomorphOfContinuousClosed C
    C.isClosedMap


theorem actual_pillow_correct_one_cap_outside (w : Bool×Bool) (p : FourCoreScreen)
    (H : ¬actual_corner_dist_sq 8 8 w.1 w.2 p≤resolvedCutoffSquare) :
    actualPillowOneCapHomeomorph w p=p :=
  dite_eq_right H

theorem actual_pillow_one_cap_identity (w : Bool×Bool) (p : FourCoreScreen)
    (H : (concreteWeldRadius 3)^2≤actual_corner_dist_sq 8 8 w.1 w.2 p) :
    actualPillowOneCapHomeomorph w p=p :=
  actual_pillow_correct_one_cap_identity_beyond_collar w p H

theorem actual_pillow_one_cap_retains_disk (w : Bool×Bool) (p : FourCoreScreen)
    (H : actual_corner_dist_sq 8 8 w.1 w.2 p≤resolvedCutoffSquare) :
    actual_corner_dist_sq 8 8 w.1 w.2 (actualPillowOneCapHomeomorph w p)≤resolvedCutoffSquare := by
  change cornerDistance w (actualPillowCorrectOneCap w p)≤resolvedCutoffSquare
  rw [chartCorner_le w p H]
  exact (patchFix w ⟨p,H⟩).property

theorem actual_pillow_one_cap_chart_readback (w : Bool×Bool) (p : FourCoreScreen)
    (H : actual_corner_dist_sq 8 8 w.1 w.2 p≤resolvedCutoffSquare) :
    ∃ q : ResolvedCornerPatch w.1 w.2, q.val=actualPillowOneCapHomeomorph w p ∧
      (((actual_four_core_screen_chart w.1 w.2) q).val)=
        actualPillowCapReparam (((actual_four_core_screen_chart w.1 w.2) ⟨p,H⟩).val) := by
  refine ⟨patchFix w ⟨p,H⟩,(chartCorner_le w p H).symm,?_⟩
  unfold patchFix
  simp [capFixDisc]

#print axioms actual_pillow_correct_one_cap_identity_beyond_collar
#print axioms actual_pillow_correct_one_cap_continuous
#print axioms actual_pillow_correct_one_cap_bijective
#print axioms actualPillowOneCapHomeomorph
#print axioms actual_pillow_one_cap_chart_readback
end
end SAQG.Full.Gravity.ProductScreen

