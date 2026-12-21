import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §27 actual flat-sheet leaf. Independently re-derived after the cloud reset;
the original bytes of this standalone module were not recovered. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen.SheetArea

def planarDisk (r : ℝ) : Set (ℝ × ℝ) := {z | z.1^2+z.2^2≤r^2}
def planarQuarterDisk (r : ℝ) : Set (ℝ × ℝ) :=
  planarDisk r ∩ {z | 0 ≤ z.1} ∩ {z | 0 ≤ z.2}

theorem planar_disk_measurable (r : ℝ) : MeasurableSet (planarDisk r) :=
  (isClosed_le (show Continuous fun z : ℝ × ℝ => z.1^2+z.2^2 by fun_prop)
    continuous_const).measurableSet

theorem planar_quarter_disk_measurable (r : ℝ) : MeasurableSet (planarQuarterDisk r) :=
  ((planar_disk_measurable r).inter (isClosed_le continuous_const continuous_fst).measurableSet).inter
    (isClosed_le continuous_const continuous_snd).measurableSet

theorem original_planar_disk_volume (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure (ℝ × ℝ)) (planarDisk r) =
      ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi := by
  let e := Complex.measurableEquivRealProd.symm
  have he : MeasurePreserving e (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm
  have h := Measure.map_apply he.measurable (Metric.isClosed_closedBall (x := (0:ℂ)) (ε := r)).measurableSet
    (μ := (volume : Measure (ℝ × ℝ)))
  rw [he.map_eq,Complex.volume_closedBall] at h
  have hs : e ⁻¹' Metric.closedBall (0:ℂ) r = planarDisk r := by
    ext z
    change dist (e z) 0 ≤ r ↔ z.1^2+z.2^2≤r^2
    rw [dist_zero_right,Complex.norm_eq_sqrt_sq_add_sq]
    change Real.sqrt (z.1^2+z.2^2)≤r ↔ z.1^2+z.2^2≤r^2
    exact Real.sqrt_le_left hr
  rw [hs] at h
  simpa only [←NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal] using h.symm

private theorem planar_preserving_neg : MeasurePreserving (fun t : ℝ => -t) volume volume :=
  ⟨measurable_neg,by
    simpa only [neg_one_mul, inv_neg, abs_neg, abs_one, ENNReal.ofReal_one, inv_one, one_smul] using
      Real.map_volume_mul_left (a:=(-1:ℝ)) (by norm_num)⟩

private theorem reflect_x_preserves :
    MeasurePreserving (fun z : ℝ×ℝ => (-z.1,z.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact planar_preserving_neg.prod (MeasurePreserving.id (volume : Measure ℝ))

private theorem reflect_y_preserves :
    MeasurePreserving (fun z : ℝ×ℝ => (z.1,-z.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod planar_preserving_neg

private theorem axis_x_null : (volume : Measure (ℝ × ℝ)) {z | z.1=0}=0 := by
  have h : {z : ℝ×ℝ | z.1=0}=({0}:Set ℝ) ×ˢ univ := by ext z; simp
  rw [h,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]

private theorem axis_y_null : (volume : Measure (ℝ × ℝ)) {z | z.2=0}=0 := by
  have h : {z : ℝ×ℝ | z.2=0}=univ ×ˢ ({0}:Set ℝ) := by ext z; simp
  rw [h,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero]

theorem original_planar_quarter_disk_area (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure (ℝ × ℝ)).real (planarQuarterDisk r) = Real.pi*r^2/4 := by
  let μ : Measure (ℝ×ℝ) := volume
  let X : Set (ℝ×ℝ) := planarDisk r ∩ {z | 0≤z.1}
  let X' : Set (ℝ×ℝ) := planarDisk r ∩ {z | z.1≤0}
  let Y : Set (ℝ×ℝ) := X ∩ {z | 0≤z.2}
  let Y' : Set (ℝ×ℝ) := X ∩ {z | z.2≤0}
  have hX : MeasurableSet X :=
    (planar_disk_measurable r).inter (isClosed_le continuous_const continuous_fst).measurableSet
  have hX' : MeasurableSet X' :=
    (planar_disk_measurable r).inter (isClosed_le continuous_fst continuous_const).measurableSet
  have hY : MeasurableSet Y :=
    hX.inter (isClosed_le continuous_const continuous_snd).measurableSet
  have hY' : MeasurableSet Y' :=
    hX.inter (isClosed_le continuous_snd continuous_const).measurableSet
  have hxpre : (fun z : ℝ×ℝ => (-z.1,z.2)) ⁻¹' X=X' := by
    ext z
    simp [X,X',planarDisk]
  have hypre : (fun z : ℝ×ℝ => (z.1,-z.2)) ⁻¹' Y=Y' := by
    ext z
    simp [Y,Y',X,planarDisk]
  have hx_eq : μ X'=μ X := by
    rw [←hxpre,←Measure.map_apply reflect_x_preserves.measurable hX,reflect_x_preserves.map_eq]
  have hy_eq : μ Y'=μ Y := by
    rw [←hypre,←Measure.map_apply reflect_y_preserves.measurable hY,reflect_y_preserves.map_eq]
  have hxu : X∪X'=planarDisk r := by
    ext z
    refine ⟨fun hz => Or.elim hz And.left And.left,fun hz=>?_⟩
    rcases le_total 0 z.1 with hp|hp
    · exact Or.inl ⟨hz,hp⟩
    · exact Or.inr ⟨hz,hp⟩
  have hyu : Y∪Y'=X := by
    ext z
    refine ⟨fun hz => Or.elim hz And.left And.left,fun hz=>?_⟩
    rcases le_total 0 z.2 with hp|hp
    · exact Or.inl ⟨hz,hp⟩
    · exact Or.inr ⟨hz,hp⟩
  have hxd : AEDisjoint μ X X' :=
    measure_mono_null (fun _ hz=>le_antisymm hz.2.2 hz.1.2) axis_x_null
  have hyd : AEDisjoint μ Y Y' :=
    measure_mono_null (fun _ hz=>le_antisymm hz.2.2 hz.1.2) axis_y_null
  have hXX : μ (planarDisk r)=μ X+μ X := by
    rw [←hxu,measure_union₀ hX'.nullMeasurableSet hxd,hx_eq]
  have hYY : μ X=μ Y+μ Y := by
    rw [←hyu,measure_union₀ hY'.nullMeasurableSet hyd,hy_eq]
  have hfin : μ (planarDisk r) ≠ ⊤ := by
    rw [original_planar_disk_volume r hr]
    rw [pow_two]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hXfin : μ X ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hYfin : μ Y ≠ ⊤ := ne_top_of_le_ne_top hXfin (measure_mono inter_subset_left)
  have hXXr := congrArg ENNReal.toReal hXX
  have hYYr := congrArg ENNReal.toReal hYY
  rw [ENNReal.toReal_add hXfin hXfin,original_planar_disk_volume r hr,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal Real.pi_nonneg] at hXXr
  rw [ENNReal.toReal_add hYfin hYfin] at hYYr
  change (μ Y).toReal=Real.pi*r^2/4
  rw [mul_comm Real.pi]
  linarith

#print axioms planar_disk_measurable
#print axioms planar_quarter_disk_measurable
#print axioms original_planar_disk_volume
#print axioms original_planar_quarter_disk_area
end SAQG.Full.Gravity.ProductScreen.SheetArea
