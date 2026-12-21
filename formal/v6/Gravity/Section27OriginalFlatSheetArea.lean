import Gravity.Section27QuietArea
import Gravity.Section27PlanarQuarterArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §27: actual quiet flat-sheet area, from the literal four mutually
disjoint cutoff patches. Re-derived from source after workspace reset. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen.SheetArea

local instance sheetAreaMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance sheetAreaBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

def sheetCutoff (s : Bool) (v : Bool×Bool) : Set (ℝ×ℝ) :=
  flatAreaBox ∩ {z | actual_corner_dist_sq 8 8 v.1 v.2 (concreteFlatSheet s z)≤resolvedCutoffSquare}

def sheetCornerCoord (v : Bool×Bool) (z : ℝ×ℝ) : ℝ×ℝ :=
  (8-sheetSign v.1*z.1,8-sheetSign v.2*z.2)

private theorem sheet_box_measurable : MeasurableSet flatAreaBox :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem sheet_box_finite : (volume : Measure (ℝ×ℝ)) flatAreaBox ≠ ∞ := by
  rw [flatAreaBox,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private theorem cutoff_radius_nonnegative : 0≤concreteWeldRadius 4 := by
  have h := concreteWeldRadius_increasing.monotone (by norm_num : (0:ℝ)≤4)
  rwa [concreteWeldRadius_interior 0 (by norm_num)] at h

private theorem sheet_cutoff_measurable (s : Bool) (v : Bool×Bool) :
    MeasurableSet (sheetCutoff s v) :=
  sheet_box_measurable.inter (isClosed_le
    ((actual_corner_dist_sq_continuous 8 8 v.1 v.2).comp
      (actual_concrete_flat_sheet_continuous s)) continuous_const).measurableSet

private theorem own_sheet_box_represented (s : Bool) (z : ℝ×ℝ) (hz : z ∈ flatAreaBox) :
    concreteFlatSheet s z =
      Quotient.mk (rectangleSeam 8 8) (s,(⟨z.1,hz.1⟩,⟨z.2,hz.2⟩)) := by
  unfold concreteFlatSheet
  apply Quotient.sound
  refine ⟨Prod.ext (Subtype.ext ?_) (Subtype.ext ?_),Or.inl rfl⟩
  · change max (-8:ℝ) (min 8 z.1)=z.1
    rw [min_eq_right hz.1.2,max_eq_right hz.1.1]
  · change max (-8:ℝ) (min 8 z.2)=z.2
    rw [min_eq_right hz.2.2,max_eq_right hz.2.1]

private theorem actual_sheet_corner_norm (s : Bool) (v : Bool×Bool)
    (z : ℝ×ℝ) (hz : z∈flatAreaBox) :
    actual_corner_dist_sq 8 8 v.1 v.2 (concreteFlatSheet s z) =
      cornerNormSq (sheetCornerCoord v z) := by
  rw [own_sheet_box_represented s z hz]
  rfl

theorem original_sheet_cutoff_is_registered_quarter (s : Bool) (v : Bool×Bool) :
    sheetCutoff s v = sheetCornerCoord v ⁻¹' planarQuarterDisk (concreteWeldRadius 4) := by
  ext z
  change (z∈flatAreaBox ∧ actual_corner_dist_sq 8 8 v.1 v.2 (concreteFlatSheet s z)≤
    resolvedCutoffSquare) ↔ sheetCornerCoord v z∈planarQuarterDisk (concreteWeldRadius 4)
  constructor
  · rintro ⟨hb,h⟩
    rw [actual_sheet_corner_norm s v z hb] at h
    change ((sheetCornerCoord v z).1^2+(sheetCornerCoord v z).2^2≤
      (concreteWeldRadius 4)^2 ∧ 0≤(sheetCornerCoord v z).1) ∧ 0≤(sheetCornerCoord v z).2
    rcases v with ⟨i,j⟩
    exact ⟨⟨h,by cases i <;> simp [sheetCornerCoord,sheetSign] <;> linarith only [hb.1.1,hb.1.2]⟩,
      by cases j <;> simp [sheetCornerCoord,sheetSign] <;> linarith only [hb.2.1,hb.2.2]⟩
  · intro h
    change ((sheetCornerCoord v z).1^2+(sheetCornerCoord v z).2^2≤
      (concreteWeldRadius 4)^2 ∧ 0≤(sheetCornerCoord v z).1) ∧ 0≤(sheetCornerCoord v z).2 at h
    have hR : (concreteWeldRadius 4)^2≤(8:ℝ)^2 :=
      (sq_le_sq₀ cutoff_radius_nonnegative (by norm_num)).mpr
        (concreteWeldRadius_outer_bound.trans (by norm_num))
    have hx : (sheetCornerCoord v z).1≤8 :=
      (sq_le_sq₀ h.1.2 (by norm_num)).mp (by nlinarith only [h.1.1,hR,sq_nonneg (sheetCornerCoord v z).2])
    have hy : (sheetCornerCoord v z).2≤8 :=
      (sq_le_sq₀ h.2 (by norm_num)).mp (by nlinarith only [h.1.1,hR,sq_nonneg (sheetCornerCoord v z).1])
    have hb : z∈flatAreaBox := by
      rcases v with ⟨i,j⟩
      change (-8≤z.1 ∧ z.1≤8) ∧ (-8≤z.2 ∧ z.2≤8)
      have hX := h.1.2
      have hY := h.2
      constructor
      · cases i <;> simp [sheetCornerCoord,sheetSign] at hX hx <;> constructor <;>
          linarith only [hX,hx]
      · cases j <;> simp [sheetCornerCoord,sheetSign] at hY hy <;> constructor <;>
          linarith only [hY,hy]
    exact ⟨hb,by rw [actual_sheet_corner_norm s v z hb]; exact h.1.1⟩

private theorem sheet_corner_measure_preserving (v : Bool×Bool) :
    MeasurePreserving (sheetCornerCoord v) volume volume := by
  have hneg : MeasurePreserving (fun x:ℝ => -x) volume volume :=
    ⟨measurable_neg,by
      simpa only [neg_one_mul, inv_neg, abs_neg, abs_one, ENNReal.ofReal_one, inv_one, one_smul] using
        Real.map_volume_mul_left (a:=(-1:ℝ)) (by norm_num)⟩
  have htrans : MeasurePreserving (fun x:ℝ => 8+x) volume volume :=
    ⟨measurable_const_add 8,map_add_left_eq_self (volume : Measure ℝ) 8⟩
  have h (i : Bool) :
      MeasurePreserving (fun x:ℝ => 8-sheetSign i*x) volume volume := by
    cases i
    · convert htrans using 1
      funext x
      simp [sheetSign]
    · convert htrans.comp hneg using 1
      funext x
      simp [sheetSign,sub_eq_add_neg]
  exact (h v.1).prod (h v.2)

theorem original_actual_each_sheet_cutoff_area (s : Bool) (v : Bool×Bool) :
    (volume : Measure (ℝ×ℝ)).real (sheetCutoff s v)=
      Real.pi*(concreteWeldRadius 4)^2/4 := by
  rw [original_sheet_cutoff_is_registered_quarter,measureReal_def,
    ←Measure.map_apply (sheet_corner_measure_preserving v).measurable (planar_quarter_disk_measurable _),
    (sheet_corner_measure_preserving v).map_eq]
  exact original_planar_quarter_disk_area _ cutoff_radius_nonnegative

private theorem sheet_cutoffs_pairwise (s : Bool) : Pairwise (Disjoint on sheetCutoff s) := by
  intro v w h
  have hne : v.1≠w.1 ∨ v.2≠w.2 := by
    by_contra! hh
    exact h (Prod.ext hh.1 hh.2)
  refine Set.disjoint_left.mpr fun z hv hw=> ?_
  exact (Set.disjoint_left.mp
    (actual_four_core_screen_charts_disjoint v.1 v.2 w.1 w.2 hne)) hv.2 hw.2

theorem original_flat_exterior_sheet_area (s : Bool) :
    (volume : Measure (ℝ×ℝ)).real (flatAreaExterior s) =
      256-Real.pi*(concreteWeldRadius 4)^2 := by
  have hc : (⋃ v, sheetCutoff s v) ⊆ flatAreaBox := by
    intro z hz
    obtain ⟨v,hv⟩ := mem_iUnion.mp hz
    exact hv.1
  have he : flatAreaExterior s=flatAreaBox \ ⋃ v, sheetCutoff s v := by
    ext z
    constructor
    · intro hz
      refine ⟨hz.1,?_⟩
      intro h
      obtain ⟨v,hv⟩ := mem_iUnion.mp h
      have hlt : resolvedCutoffSquare < actual_corner_dist_sq 8 8 v.1 v.2 (concreteFlatSheet s z) :=
        mem_iInter.mp hz.2 v
      exact hlt.not_ge hv.2
    · intro hz
      refine ⟨hz.1,mem_iInter.mpr fun v=>?_⟩
      change resolvedCutoffSquare < actual_corner_dist_sq 8 8 v.1 v.2 (concreteFlatSheet s z)
      exact lt_of_not_ge fun hv=>hz.2 (mem_iUnion.mpr ⟨v,⟨hz.1,hv⟩⟩)
  have hbox : (volume : Measure (ℝ×ℝ)).real flatAreaBox=256 := by
    rw [measureReal_def,flatAreaBox,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,ENNReal.toReal_mul]
    norm_num
  rw [he,measureReal_sdiff hc (MeasurableSet.iUnion (sheet_cutoff_measurable s)) sheet_box_finite,
    measureReal_iUnion_fintype (sheet_cutoffs_pairwise s) (sheet_cutoff_measurable s)
      (fun _=>ne_top_of_le_ne_top sheet_box_finite (measure_mono inter_subset_left)),hbox]
  simp only [original_actual_each_sheet_cutoff_area,Finset.sum_const,Finset.card_univ,
    Fintype.card_prod,Fintype.card_bool]
  ring

theorem original_flat_quiet_sheet_total_area (s : Bool) :
    (concreteFlatQuietArea s).real univ = 256-Real.pi*(concreteWeldRadius 4)^2 := by
  rw [measureReal_def,concreteFlatQuietArea,Measure.map_apply
    (actual_concrete_flat_sheet_continuous s).measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact original_flat_exterior_sheet_area s

#print axioms original_sheet_cutoff_is_registered_quarter
#print axioms original_actual_each_sheet_cutoff_area
#print axioms original_flat_exterior_sheet_area
#print axioms original_flat_quiet_sheet_total_area
end SAQG.Full.Gravity.ProductScreen.SheetArea
