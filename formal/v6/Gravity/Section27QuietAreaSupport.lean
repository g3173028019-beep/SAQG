import Gravity.Section27QuietAreaCap
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The concrete quiet area is positive on each nonempty open set of the
actual sewn quotient, including at a weld cap or a rectangle seam.
In the chart preimage we move slightly into the real cap or sheet
interior and then use planar Lebesgue measure. -/

noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

local instance : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance : BorelSpace FourCoreScreen := ⟨rfl⟩

private theorem near_one_below {W : Set ℝ} (h : W ∈ 𝓝 (1:ℝ)) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ t∈W := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp h
  let d := min ε 1 / 2
  have hd : 0<d := half_pos (lt_min hε zero_lt_one)
  have hu : d≤1/2 := div_le_div_of_nonneg_right (min_le_right ε 1) (by norm_num)
  have hδ : d<ε := lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left ε 1)
    (by norm_num)) (half_lt_self hε)
  refine ⟨1-d,by linarith,by linarith,hsub ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hd]
  exact hδ

private theorem cap_sq_scale (t : ℝ) (z : ℝ×ℝ) :
    cornerNormSq (cornerScale t z)=t^2*cornerNormSq z := by
  simp [cornerNormSq,cornerScale] <;> ring

private theorem scale_ball_strict (z : ℝ×ℝ) (hz : cornerNormSq z≤(4:ℝ)^2)
    (t : ℝ) (ht : 0<t) (ht' : t<1) : cornerNormSq (cornerScale t z)<(4:ℝ)^2 := by
  rw [cap_sq_scale]
  have h : t^2 < (1:ℝ)^2 := (sq_lt_sq₀ ht.le zero_le_one).2 ht'
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz (sq_nonneg _)) (by nlinarith)

private theorem cap_scale_cont (z : ℝ×ℝ) : Continuous (fun t : ℝ=>cornerScale t z) :=
  (continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const)

private theorem cap_scale_one (z : ℝ×ℝ) : cornerScale 1 z=z := by
  simp [cornerScale]

theorem actual_open_cap_patch_quiet_area_positive (v : Bool×Bool) {U : Set FourCoreScreen}
    (hU : IsOpen U) (hI : (U∩actualQuietCapPatch v).Nonempty) :
    0<concreteCapQuietArea v U := by
  obtain ⟨p,hpu,hpc⟩ := hI
  let z := actual_four_core_screen_chart v.1 v.2 ⟨p,hpc⟩
  have hz : z.val∈capAreaDisk := z.property
  have hat : capCartesianToScreen v z.val=p := by
    have hCl : clampCap z.val=z := Subtype.ext (actual_clamp_cap_is_exact _ hz)
    simp [capCartesianToScreen,hCl,z]
  let V := capCartesianToScreen v ⁻¹' U
  have hV : IsOpen V := hU.preimage (actual_cap_cartesian_to_screen_continuous v)
  have hn : {t : ℝ | cornerScale t z.val ∈ V} ∈ 𝓝 (1:ℝ) :=
    (hV.preimage (cap_scale_cont z.val)).mem_nhds
      (by change capCartesianToScreen v (cornerScale 1 z.val)∈U
          simpa only [cap_scale_one,hat] using hpu)
  obtain ⟨t,ht,ht',hTV⟩ := near_one_below hn
  let D := {q : ℝ×ℝ | cornerNormSq q < (4:ℝ)^2}
  have hD : IsOpen D := by
    have hC : Continuous cornerNormSq := by unfold cornerNormSq; fun_prop
    exact isOpen_lt hC continuous_const
  have hPV : 0<(volume : Measure (ℝ×ℝ)) (V∩D) :=
    (hV.inter hD).measure_pos volume
      ⟨cornerScale t z.val,hTV,scale_ball_strict z.val hz t ht ht'⟩
  have hM : (volume : Measure (ℝ×ℝ)) (V∩D)≤volume (V∩capAreaDisk) :=
    measure_mono (fun q hq=>⟨hq.1,by
      change cornerNormSq q≤(4:ℝ)^2
      exact le_of_lt (show cornerNormSq q<(4:ℝ)^2 from hq.2)⟩)
  have hcmp := actual_cartesian_cap_area_sandwich.1 V
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hV.measurableSet] at hcmp
  rw [concreteCapQuietArea,Measure.map_apply
    (actual_cap_cartesian_to_screen_continuous v).measurable hU.measurableSet]
  exact lt_of_lt_of_le (CanonicallyOrderedAdd.mul_pos.mpr
    ⟨ENNReal.ofReal_pos.mpr (by norm_num),hPV.trans_le hM⟩) hcmp

private theorem flat_on_own_rep (s : Bool) (z : Rect 8 8) :
    concreteFlatSheet s (z.1.val,z.2.val)=Quotient.mk (rectangleSeam 8 8) (s,z) := by
  unfold concreteFlatSheet
  apply Quotient.sound
  refine ⟨Prod.ext (Subtype.ext ?_) (Subtype.ext ?_),Or.inl rfl⟩
  · change max (-8:ℝ) (min 8 z.1.val)=z.1.val
    rw [min_eq_right z.1.property.2,max_eq_right z.1.property.1]
  · change max (-8:ℝ) (min 8 z.2.val)=z.2.val
    rw [min_eq_right z.2.property.2,max_eq_right z.2.property.1]

private theorem scale_sheet_coordinate (t x : ℝ) (ht : 0<t) (ht' : t<1)
    (hx : x∈Icc (-8:ℝ) 8) : t*x∈Ioo (-8:ℝ) 8 := by
  change -8<t*x ∧ t*x<8
  exact ⟨lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_left hx.1 ht.le),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2 ht.le) (by linarith)⟩

theorem actual_open_noncap_point_quiet_flat_area_positive {U : Set FourCoreScreen}
    (hU : IsOpen U) (p : FourCoreScreen) (hp : p∈U)
    (hNot : ∀ v, p∉actualQuietCapPatch v) : ∃ s, 0<concreteFlatQuietArea s U := by
  revert hp hNot
  refine Quotient.inductionOn p ?_
  rintro ⟨s,z⟩ hp hNot
  refine ⟨s,?_⟩
  let q : ℝ×ℝ := (z.1.val,z.2.val)
  let C := ⋂ v : Bool×Bool,
    {w : ℝ×ℝ | resolvedCutoffSquare <
      actual_corner_dist_sq 8 8 v.1 v.2 (concreteFlatSheet s w)}
  let V := concreteFlatSheet s ⁻¹' U
  have hC : IsOpen C := by
    apply isOpen_iInter_of_finite
    intro v
    exact isOpen_lt continuous_const ((actual_corner_dist_sq_continuous 8 8 v.1 v.2).comp
      (actual_concrete_flat_sheet_continuous s))
  have hV : IsOpen V := hU.preimage (actual_concrete_flat_sheet_continuous s)
  have hq : q∈V∩C := by
    constructor
    · change concreteFlatSheet s (z.1.val,z.2.val)∈U
      rw [flat_on_own_rep]
      exact hp
    · apply mem_iInter.mpr
      intro v
      change resolvedCutoffSquare <
        actual_corner_dist_sq 8 8 v.1 v.2 (concreteFlatSheet s (z.1.val,z.2.val))
      rw [flat_on_own_rep]
      exact lt_of_not_ge (hNot v)
  have hn : {t : ℝ | cornerScale t q ∈ V∩C} ∈ 𝓝 (1:ℝ) :=
    ((hV.inter hC).preimage (cap_scale_cont q)).mem_nhds
      (by change cornerScale 1 q∈V∩C; simpa only [cap_scale_one] using hq)
  obtain ⟨t,ht,ht',hT⟩ := near_one_below hn
  let D := Ioo (-8:ℝ) 8 ×ˢ Ioo (-8:ℝ) 8
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_Ioo
  have htVD : cornerScale t q∈(V∩C)∩D :=
    ⟨hT,scale_sheet_coordinate t z.1.val ht ht' z.1.property,
      scale_sheet_coordinate t z.2.val ht ht' z.2.property⟩
  have hP : 0<(volume : Measure (ℝ×ℝ)) ((V∩C)∩D) :=
    ((hV.inter hC).inter hD).measure_pos volume ⟨_,htVD⟩
  have hM : ((V∩C)∩D) ⊆ V∩flatAreaExterior s := fun w hw =>
    ⟨hw.1.1,⟨⟨Ioo_subset_Icc_self hw.2.1,Ioo_subset_Icc_self hw.2.2⟩,hw.1.2⟩⟩
  rw [concreteFlatQuietArea,Measure.map_apply
    (actual_concrete_flat_sheet_continuous s).measurable hU.measurableSet,
    Measure.restrict_apply hV.measurableSet]
  exact hP.trans_le (measure_mono hM)

theorem actual_four_core_quiet_area_open_positive {U : Set FourCoreScreen}
    (hU : IsOpen U) (hne : U.Nonempty) : 0<actualFourCoreQuietArea U := by
  obtain ⟨p,hp⟩ := hne
  rw [actualFourCoreQuietArea,Measure.add_apply,Measure.sum_apply _ hU.measurableSet,
    Measure.sum_apply _ hU.measurableSet,tsum_fintype,tsum_fintype]
  by_cases h : ∃ v, p∈actualQuietCapPatch v
  · obtain ⟨v,hv⟩ := h
    have ha := actual_open_cap_patch_quiet_area_positive v hU ⟨p,hp,hv⟩
    have hs := Finset.single_le_sum (f:=fun w=>concreteCapQuietArea w U)
      (fun _ _=>zero_le) (Finset.mem_univ v)
    exact ha.trans_le (hs.trans le_self_add)
  · obtain ⟨s,ha⟩ := actual_open_noncap_point_quiet_flat_area_positive hU p hp
      (fun v hv=>h ⟨v,hv⟩)
    have hs := Finset.single_le_sum (f:=fun w=>concreteFlatQuietArea w U)
      (fun _ _=>zero_le) (Finset.mem_univ s)
    exact ha.trans_le (hs.trans le_add_self)

instance actual_quiet_area_is_open_positive : actualFourCoreQuietArea.IsOpenPosMeasure :=
  ⟨fun _ hU hne => (actual_four_core_quiet_area_open_positive hU hne).ne'⟩

#print axioms actual_open_cap_patch_quiet_area_positive
#print axioms actual_open_noncap_point_quiet_flat_area_positive
#print axioms actual_four_core_quiet_area_open_positive
#print axioms actual_quiet_area_is_open_positive
end SAQG.Full.Gravity.ProductScreen
