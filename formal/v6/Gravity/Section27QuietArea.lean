import Gravity.Section27SpecimenMeasure
import Gravity.Section27ClosedPulse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Literal quiet area on the actual four-cap closed specimen. The four
Cartesian cap pieces carry the square root of their genuine metric
determinant; the two sheet exteriors carry ordinary two-dimensional
Lebesgue area, chopped at the actual weld boundaries. This measure is
different from the already formalized curvature measure K dA. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 350000
open Set Topology MeasureTheory
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen

local instance : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance : BorelSpace FourCoreScreen := ⟨rfl⟩

def capE₀ : ℝ×ℝ := (1,0)
def capE₁ : ℝ×ℝ := (0,1)

def concreteCapAreaDet (z : ℝ×ℝ) : ℝ :=
  concreteCapMetric z capE₀ capE₀ * concreteCapMetric z capE₁ capE₁ -
    (concreteCapMetric z capE₀ capE₁)^2

def concreteCapAreaWeight (z : ℝ×ℝ) : ℝ := Real.sqrt (concreteCapAreaDet z)

private theorem twoform_gram_det (a b c d s : ℝ) :
    (a*a+s*(c*c))*(b*b+s*(d*d))-(a*b+s*(c*d))^2=s*(a*d-b*c)^2 := by ring

theorem actual_cartesian_cap_det_away (z : ℝ×ℝ) (hz : 0<cornerNormSq z) :
    concreteCapAreaDet z =
      (coreRadius actualSmoothUnitCore.w (1/2) (cornerRad z) / cornerRad z)^2 := by
  have hr : cornerRad z≠0 := (Real.sqrt_pos.mpr hz).ne'
  have cross : radialForm z capE₀ * angularForm z capE₁ -
      radialForm z capE₁ * angularForm z capE₀ = (cornerRad z)⁻¹ := by
    simp [radialForm,angularForm,capE₀,capE₁]
    field_simp [hr,hz.ne']
    simp [cornerNormSq] <;> ring
  unfold concreteCapAreaDet
  simp only [concreteCapMetric,hz.ne',if_false]
  rw [twoform_gram_det,cross,div_pow]
  ring

theorem actual_cartesian_cap_area_weight_continuous : Continuous concreteCapAreaWeight := by
  have h (v w : ℝ×ℝ) : Continuous (fun z=>concreteCapMetric z v w) := by
    have hArg : Continuous (fun z : ℝ×ℝ => (z,(v,w))) :=
      continuous_id.prodMk continuous_const
    have hGa : Continuous (fun q : CapMetricInput => concreteCapMetric q.1 q.2.1 q.2.2) :=
      actual_concrete_cap_cartesian_smooth.continuous
    exact hGa.comp hArg
  exact ((h capE₀ capE₀).mul (h capE₁ capE₁) |>.sub ((h capE₀ capE₁).pow 2)).sqrt

theorem actual_cartesian_cap_area_weight_bounds (z : ℝ×ℝ) :
    (1/2:ℝ) ≤ concreteCapAreaWeight z ∧ concreteCapAreaWeight z≤1 := by
  have hn : 0≤cornerNormSq z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases hn.eq_or_lt with h | h
  · have hm (v w : ℝ×ℝ) : concreteCapMetric z v w=flatDot v w := by
      unfold concreteCapMetric
      exact if_pos h.symm
    have hw : concreteCapAreaWeight z=1 := by
      unfold concreteCapAreaWeight concreteCapAreaDet
      simp only [hm]
      norm_num [flatDot,capE₀,capE₁]
    rw [hw]
    norm_num
  have hr : 0<cornerRad z := Real.sqrt_pos.mpr h
  have hl := core_radius_lower actualSmoothUnitCore (1/2) (cornerRad z) (by norm_num) hr.le
  have hi : 0≤∫ v in (0:ℝ)..cornerRad z,(cornerRad z-v)*actualSmoothUnitCore.w v :=
    intervalIntegral.integral_nonneg hr.le
      (fun v hv=>mul_nonneg (sub_nonneg.mpr hv.2) (actualSmoothUnitCore.nonneg v))
  have hu : coreRadius actualSmoothUnitCore.w (1/2) (cornerRad z)≤cornerRad z := by
    unfold coreRadius
    linarith
  have hs : 0≤coreRadius actualSmoothUnitCore.w (1/2) (cornerRad z) :=
    (core_positive_radius actualSmoothUnitCore (1/2) (cornerRad z) (by norm_num) (by norm_num) hr).le
  rw [concreteCapAreaWeight,actual_cartesian_cap_det_away z h,Real.sqrt_sq (div_nonneg hs hr.le)]
  exact ⟨(le_div_iff₀ hr).2 (by linarith),
    (div_le_one hr).2 hu⟩

def capAreaDisk : Set (ℝ×ℝ) := {z | cornerNormSq z≤(4:ℝ)^2}

theorem actual_cap_area_disk_measurable : MeasurableSet capAreaDisk := by
  have h : Continuous cornerNormSq := by unfold cornerNormSq; fun_prop
  exact isClosed_le h continuous_const |>.measurableSet

private theorem capAreaDisk_finite : (volume : Measure (ℝ×ℝ)) capAreaDisk < ⊤ := by
  have inc : capAreaDisk ⊆ Icc (-4:ℝ) 4 ×ˢ Icc (-4:ℝ) 4 := by
    intro z hz
    change z.1^2+z.2^2≤(4:ℝ)^2 at hz
    change (-(4:ℝ)≤z.1 ∧ z.1≤4) ∧ (-(4:ℝ)≤z.2 ∧ z.2≤4)
    constructor <;> constructor <;> nlinarith only [hz, sq_nonneg z.1, sq_nonneg z.2]
  refine lt_of_le_of_lt (measure_mono inc) ?_
  change ((volume : Measure ℝ).prod volume) (Icc (-4:ℝ) 4 ×ˢ Icc (-4:ℝ) 4)<⊤
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (measure_Icc_lt_top) (measure_Icc_lt_top)

def capAreaCartesian : Measure (ℝ×ℝ) :=
  (volume.restrict capAreaDisk).withDensity (fun z=>ENNReal.ofReal (concreteCapAreaWeight z))

theorem actual_cartesian_cap_area_sandwich :
    ENNReal.ofReal (1/2:ℝ) • (volume.restrict capAreaDisk) ≤ capAreaCartesian ∧
      capAreaCartesian ≤ volume.restrict capAreaDisk := by
  constructor
  · have hc : (volume.restrict capAreaDisk).withDensity (fun _=>ENNReal.ofReal (1/2:ℝ)) =
        ENNReal.ofReal (1/2:ℝ) • (volume.restrict capAreaDisk) := withDensity_const _
    rw [←hc]
    exact withDensity_mono (ae_of_all _ (fun z=>
      ENNReal.ofReal_le_ofReal (actual_cartesian_cap_area_weight_bounds z).1))
  · calc
      capAreaCartesian ≤ (volume.restrict capAreaDisk).withDensity (fun _ => (1:ℝ≥0∞)) :=
        withDensity_mono (ae_of_all _ (fun z=>by
          simpa only [ENNReal.ofReal_one] using
            ENNReal.ofReal_le_ofReal (actual_cartesian_cap_area_weight_bounds z).2))
      _ = volume.restrict capAreaDisk := withDensity_one

def clampCap (z : ℝ×ℝ) : CornerDisc 4 :=
  ⟨cornerScale (4 / max 4 (cornerRad z)) z, by
    have hd : 0 < max 4 (cornerRad z) := (show (0:ℝ)<4 by norm_num).trans_le (le_max_left _ _)
    have hc : 0≤4 / max 4 (cornerRad z) :=
      div_nonneg (show (0:ℝ)≤4 by norm_num) hd.le
    have hR : cornerRad (cornerScale (4/max 4 (cornerRad z)) z)≤4 := by
      rw [corner_scale_rad _ hc,mul_comm,←mul_div_assoc,div_le_iff₀ hd]
      rw [mul_comm (4:ℝ) (max 4 (cornerRad z))]
      exact mul_le_mul_of_nonneg_right (le_max_right (4:ℝ) (cornerRad z))
        (show (0:ℝ)≤4 by norm_num)
    change cornerNormSq (cornerScale (4 / max 4 (cornerRad z)) z)≤(4:ℝ)^2
    rw [←Real.sq_sqrt (show 0≤cornerNormSq (cornerScale (4/max 4 (cornerRad z)) z) from
      add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR 2⟩

theorem actual_clamp_cap_is_exact (z : ℝ×ℝ) (hz : z∈capAreaDisk) :
    (clampCap z).val=z := by
  have h : cornerRad z≤4 := (Real.sqrt_le_iff).2 ⟨by norm_num,hz⟩
  change cornerScale (4/max 4 (cornerRad z)) z=z
  rw [max_eq_left h]
  norm_num [cornerScale]

theorem actual_clamp_cap_continuous : Continuous clampCap := by
  have hRadius : Continuous cornerRad := by unfold cornerRad cornerNormSq; fun_prop
  have hDen : Continuous (fun z : ℝ×ℝ => max (4:ℝ) (cornerRad z)) :=
    continuous_const.max hRadius
  have hNum : Continuous (fun _ : ℝ×ℝ => (4:ℝ)) := continuous_const
  have hDiv : Continuous (fun z : ℝ×ℝ => (4:ℝ)/max 4 (cornerRad z)) :=
    hNum.div hDen (fun z=>
      ((show (0:ℝ)<4 by norm_num).trans_le (le_max_left 4 (cornerRad z))).ne')
  exact (Continuous.prodMk (hDiv.mul continuous_fst) (hDiv.mul continuous_snd)).subtype_mk _

def capCartesianToScreen (v : Bool×Bool) (z : ℝ×ℝ) : FourCoreScreen :=
  ((actual_four_core_screen_chart v.1 v.2).symm (clampCap z)).val

theorem actual_cap_cartesian_to_screen_continuous (v : Bool×Bool) :
    Continuous (capCartesianToScreen v) :=
  continuous_subtype_val.comp
    ((actual_four_core_screen_chart v.1 v.2).symm.continuous.comp actual_clamp_cap_continuous)

def concreteCapQuietArea (v : Bool×Bool) : Measure FourCoreScreen :=
  Measure.map (capCartesianToScreen v) capAreaCartesian

private def flatCoordinateClamp (x : ℝ) : Icc (-8:ℝ) 8 :=
  ⟨max (-8) (min 8 x),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

private theorem flatCoordinateClamp_continuous : Continuous flatCoordinateClamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

def concreteFlatSheet (side : Bool) (z : ℝ×ℝ) : FourCoreScreen :=
  Quotient.mk _ (side,flatCoordinateClamp z.1,flatCoordinateClamp z.2)

theorem actual_concrete_flat_sheet_continuous (s : Bool) : Continuous (concreteFlatSheet s) := by
  have hQ : Continuous (fun q : Bool×Rect 8 8 =>
      (Quotient.mk (rectangleSeam 8 8) q : FourCoreScreen)) := continuous_quotient_mk'
  have hS : Continuous (fun z : ℝ×ℝ =>
      (s,flatCoordinateClamp z.1,flatCoordinateClamp z.2)) :=
    continuous_const.prodMk ((flatCoordinateClamp_continuous.comp continuous_fst).prodMk
      (flatCoordinateClamp_continuous.comp continuous_snd))
  exact hQ.comp hS

def flatAreaBox : Set (ℝ×ℝ) := Icc (-8:ℝ) 8 ×ˢ Icc (-8:ℝ) 8
def flatAreaExterior (s : Bool) : Set (ℝ×ℝ) :=
  flatAreaBox ∩ ⋂ v : Bool×Bool,
    {z | resolvedCutoffSquare < actual_corner_dist_sq 8 8 v.1 v.2 (concreteFlatSheet s z)}

theorem actual_flat_exterior_measurable (s : Bool) : MeasurableSet (flatAreaExterior s) := by
  apply (measurableSet_Icc.prod measurableSet_Icc).inter
  apply MeasurableSet.iInter
  intro v
  exact (isOpen_lt continuous_const
    ((actual_corner_dist_sq_continuous 8 8 v.1 v.2).comp
      (actual_concrete_flat_sheet_continuous s))).measurableSet

def concreteFlatQuietArea (s : Bool) : Measure FourCoreScreen :=
  Measure.map (concreteFlatSheet s) (volume.restrict (flatAreaExterior s))

def actualFourCoreQuietArea : Measure FourCoreScreen :=
  Measure.sum concreteCapQuietArea + Measure.sum concreteFlatQuietArea

theorem actual_concrete_cap_area_finite (v : Bool×Bool) : concreteCapQuietArea v univ<⊤ := by
  rw [concreteCapQuietArea,Measure.map_apply (actual_cap_cartesian_to_screen_continuous v).measurable
    MeasurableSet.univ,preimage_univ]
  have hu := (actual_cartesian_cap_area_sandwich.2) univ
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at hu
  exact lt_of_le_of_lt hu capAreaDisk_finite

theorem actual_concrete_flat_area_finite (s : Bool) : concreteFlatQuietArea s univ<⊤ := by
  rw [concreteFlatQuietArea,Measure.map_apply (actual_concrete_flat_sheet_continuous s).measurable
    MeasurableSet.univ,preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have h : (volume : Measure (ℝ×ℝ)) flatAreaBox < ⊤ := by
    change ((volume : Measure ℝ).prod volume) (Icc (-8:ℝ) 8 ×ˢ Icc (-8:ℝ) 8) < ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  exact lt_of_le_of_lt (measure_mono inter_subset_left) h

instance actual_four_core_quiet_area_finite : IsFiniteMeasure actualFourCoreQuietArea := by
  constructor
  rw [actualFourCoreQuietArea,Measure.add_apply,Measure.sum_apply _ MeasurableSet.univ,
    Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,tsum_fintype]
  apply ENNReal.add_lt_top.mpr
  exact ⟨ENNReal.sum_lt_top.mpr (fun v _=>actual_concrete_cap_area_finite v),
    ENNReal.sum_lt_top.mpr (fun s _=>actual_concrete_flat_area_finite s)⟩

theorem actual_concrete_cap_area_positive (v : Bool×Bool) : 0<concreteCapQuietArea v univ := by
  rw [concreteCapQuietArea,Measure.map_apply (actual_cap_cartesian_to_screen_continuous v).measurable
    MeasurableSet.univ,preimage_univ]
  have h := (actual_cartesian_cap_area_sandwich.1) univ
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter] at h
  have inc : Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 ⊆ capAreaDisk := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x^2+y^2≤(4:ℝ)^2
    have h₁ : x^2≤(1:ℝ)^2 := (sq_le_sq).2 (by simpa using abs_le.mpr hx)
    have h₂ : y^2≤(1:ℝ)^2 := (sq_le_sq).2 (by simpa using abs_le.mpr hy)
    linarith
  have hp : 0<(volume : Measure (ℝ×ℝ)) (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) := by
    change 0<((volume : Measure ℝ).prod volume) (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)
    simp only [Measure.prod_prod,Real.volume_Icc]
    exact CanonicallyOrderedAdd.mul_pos.mpr
      ⟨ENNReal.ofReal_pos.mpr (by norm_num), ENNReal.ofReal_pos.mpr (by norm_num)⟩
  exact lt_of_lt_of_le (CanonicallyOrderedAdd.mul_pos.mpr
    ⟨ENNReal.ofReal_pos.mpr (by norm_num), lt_of_lt_of_le hp (measure_mono inc)⟩) h

theorem actual_four_core_quiet_area_positive : 0<quietArea actualFourCoreQuietArea := by
  unfold quietArea
  have hfinite : actualFourCoreQuietArea univ < ⊤ := measure_lt_top _ _
  apply ENNReal.toReal_pos (ne_of_gt ?_) hfinite.ne
  rw [actualFourCoreQuietArea,Measure.add_apply,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  have h := Finset.single_le_sum (f:=fun v=>concreteCapQuietArea v univ)
    (fun _ _=>zero_le) (Finset.mem_univ (false,false))
  exact lt_of_lt_of_le (actual_concrete_cap_area_positive (false,false)) (h.trans le_self_add)

#print axioms actual_cartesian_cap_det_away
#print axioms actual_cartesian_cap_area_sandwich
#print axioms actual_clamp_cap_is_exact
#print axioms actual_cap_cartesian_to_screen_continuous
#print axioms actual_flat_exterior_measurable
#print axioms actual_four_core_quiet_area_finite
#print axioms actual_four_core_quiet_area_positive

end SAQG.Full.Gravity.ProductScreen
