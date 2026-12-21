import Gravity.Section27ActualIsoCapArea
import Gravity.Section27WeldJacobians

/-! Actual angular doubling of the registered cap square branch. The two
honest open half-planes map injectively onto the same slit plane; their
omitted axes/ray are Lebesgue null. The resulting identity is for measures
on all Borel subsets, so no radial-test restriction is involved. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen

def actualPillowScaledSquare (q : ℝ×ℝ) : ℝ×ℝ :=
  cornerScale isoWeldScale (unfoldedCornerSquare q)

def ActualPillowCapDisk : Set (ℝ×ℝ) :=
  {q | cornerNormSq q≤ isothermalRadius 4/isoWeldScale}

def pillowNativeHalf (side : Bool) : Set (ℝ×ℝ) :=
  ActualPillowCapDisk ∩ (if side then {q | 0<q.1} else {q | q.1<0})

def actualPillowLiftCapArea : Measure (ℝ×ℝ) :=
  (volume.restrict ActualPillowCapDisk).withDensity
    (fun q=>ENNReal.ofReal (actualPillowCapWeightSq (cornerNormSq q)))

private theorem actual_square_norm_sq (q : ℝ×ℝ) :
    cornerNormSq (unfoldedCornerSquare q)=(cornerNormSq q)^2 := by
  simpa only [rawCornerSquare,sheetSign,if_true,one_mul,unfoldedCornerSquare] using
    actual_raw_corner_normSq true q

theorem actual_scaled_square_angle_doubles (r θ : ℝ) :
    actualPillowScaledSquare (r*Real.cos θ,r*Real.sin θ) =
      (isoWeldScale*r^2*Real.cos (2*θ),isoWeldScale*r^2*Real.sin (2*θ)) := by
  dsimp [actualPillowScaledSquare,cornerScale,unfoldedCornerSquare]
  rw [Real.cos_two_mul,Real.sin_two_mul]
  apply Prod.ext
  · linear_combination -(isoWeldScale*r^2)*(Real.cos_sq_add_sin_sq θ)
  · ring

theorem actual_scaled_square_radius (q : ℝ×ℝ) :
    cornerRad (actualPillowScaledSquare q)=isoWeldScale*cornerNormSq q := by
  unfold actualPillowScaledSquare
  rw [corner_scale_rad _ isoWeldScale_pos.le,cornerRad,actual_square_norm_sq,
    Real.sqrt_sq (show 0≤cornerNormSq q from add_nonneg (sq_nonneg _) (sq_nonneg _))]

theorem actual_scaled_square_neg (q : ℝ×ℝ) :
    actualPillowScaledSquare (-q)=actualPillowScaledSquare q := by
  apply Prod.ext <;> simp [actualPillowScaledSquare,unfoldedCornerSquare,cornerScale] <;> ring

theorem actual_scaled_square_into_slit (q : ℝ×ℝ) (hq : q.1≠0) :
    actualPillowScaledSquare q∈polarCoord.source := by
  change 0< isoWeldScale*(q.1^2-q.2^2) ∨ isoWeldScale*(2*q.1*q.2)≠0
  by_cases h : q.2=0
  · left
    rw [h,zero_pow (by decide : (2:ℕ)≠0),sub_zero]
    exact mul_pos isoWeldScale_pos (sq_pos_of_ne_zero hq)
  · exact Or.inr (mul_ne_zero isoWeldScale_pos.ne'
      (mul_ne_zero (mul_ne_zero (by norm_num) hq) h))

private theorem actual_right_square_root (w : ℝ×ℝ) (hw : w∈polarCoord.source) :
    ∃ z : ℝ×ℝ, 0<z.1 ∧ unfoldedCornerSquare z=w := by
  let R := cornerRad w
  have hR : 0≤R := actual_cap_radius_nonnegative w
  have hN : R^2=w.1^2+w.2^2 := actual_cap_radius_sq w
  have hp : 0<R+w.1 := by
    rcases (show 0<w.1 ∨ w.2≠0 from hw) with h|h
    · linarith
    · have hs : (|w.1|)^2<R^2 := by
        rw [sq_abs,hN]
        exact lt_add_of_pos_right _ (sq_pos_of_ne_zero h)
      have hl := ((sq_lt_sq₀ (abs_nonneg _) hR).mp hs)
      linarith only [(abs_lt.mp hl).1]
  let x := Real.sqrt ((R+w.1)/2)
  let y := w.2/(2*x)
  have hx : 0<x := Real.sqrt_pos.mpr (half_pos hp)
  have hx2 : x^2=(R+w.1)/2 := Real.sq_sqrt (half_pos hp).le
  have hy2 : y^2=(R-w.1)/2 := by
    unfold y
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) hx.ne'))).mpr
    rw [mul_pow,hx2]
    nlinarith only [hN]
  refine ⟨(x,y),hx,?_⟩
  apply Prod.ext
  · change x^2-y^2=w.1
    rw [hx2,hy2]
    ring
  · change 2*x*y=w.2
    unfold y
    field_simp [hx.ne']

theorem actual_scaled_square_positive_branch_surject (w : ℝ×ℝ)
    (hw : w∈polarCoord.source) :
    ∃ z : ℝ×ℝ, 0<z.1 ∧ actualPillowScaledSquare z=w := by
  let u := cornerScale isoWeldScale⁻¹ w
  have hu : u∈polarCoord.source := by
    change 0< isoWeldScale⁻¹*w.1 ∨ isoWeldScale⁻¹*w.2≠0
    rcases (show 0<w.1 ∨ w.2≠0 from hw) with hp|hn
    · exact Or.inl (mul_pos (inv_pos.mpr isoWeldScale_pos) hp)
    · exact Or.inr (mul_ne_zero (inv_ne_zero isoWeldScale_pos.ne') hn)
  obtain ⟨q,hq,h⟩ := actual_right_square_root u hu
  refine ⟨q,hq,?_⟩
  unfold actualPillowScaledSquare
  rw [h]
  apply Prod.ext <;> simp only [u,cornerScale] <;>
     rw [←mul_assoc,mul_inv_cancel₀ isoWeldScale_pos.ne',one_mul]

theorem actual_native_half_square_image (side : Bool) :
    actualPillowScaledSquare '' pillowNativeHalf side=
      ActualIsoCapDisc ∩ polarCoord.source := by
  ext w
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hd : cornerNormSq q≤ isothermalRadius 4/isoWeldScale := hq.1
    have hn : q.1≠0 := by
      cases side
      · exact (show q.1<0 from hq.2).ne
      · exact (show 0<q.1 from hq.2).ne'
    refine ⟨?_,actual_scaled_square_into_slit q hn⟩
    change cornerRad (actualPillowScaledSquare q)≤ isothermalRadius 4
    rw [actual_scaled_square_radius,mul_comm]
    exact (le_div_iff₀ isoWeldScale_pos).mp hd
  · rintro ⟨hw,hS⟩
    obtain ⟨q,hq,E⟩ := actual_scaled_square_positive_branch_surject w hS
    have hC : cornerNormSq q≤ isothermalRadius 4/isoWeldScale := by
      apply (le_div_iff₀ isoWeldScale_pos).mpr
      rw [mul_comm,←actual_scaled_square_radius,E]
      exact hw
    cases side
    · have hn : cornerNormSq (-q)=cornerNormSq q := by simp [cornerNormSq]
      refine ⟨-q,⟨?_,?_⟩,?_⟩
      · change cornerNormSq (-q)≤ isothermalRadius 4/isoWeldScale
        rwa [hn]
      · change -(q.1)<0
        exact neg_neg_of_pos hq
      · rwa [actual_scaled_square_neg]
    · exact ⟨q,⟨hC,hq⟩,E⟩

theorem actual_pillow_scaled_square_injOn_half (side : Bool) :
    Set.InjOn actualPillowScaledSquare (pillowNativeHalf side) := by
  have hScale : Function.Injective (cornerScale isoWeldScale) := by
    intro x y h
    exact Prod.ext (mul_left_cancel₀ isoWeldScale_pos.ne' (congrArg Prod.fst h))
      (mul_left_cancel₀ isoWeldScale_pos.ne' (congrArg Prod.snd h))
  have hRight {x y : ℝ×ℝ} (hx : 0<x.1) (hy : 0<y.1)
      (he : actualPillowScaledSquare x=actualPillowScaledSquare y) : x=y := by
    have h := hScale he
    have E := congrArg cornerInvRight h
    rwa [actual_corner_right_inverse x hx,actual_corner_right_inverse y hy] at E
  intro x hx y hy e
  cases side
  · have hz (q : ℝ×ℝ) (h : q∈pillowNativeHalf false) : 0<(-q).1 :=
      neg_pos.mpr (show q.1<0 from h.2)
    have ee : actualPillowScaledSquare (-x)=actualPillowScaledSquare (-y) := by
      simpa only [actual_scaled_square_neg] using e
    exact neg_injective (hRight (hz x hx) (hz y hy) ee)
  · exact hRight hx.2 hy.2 e

def actualPillowSquareDerivative (q : ℝ×ℝ) : (ℝ×ℝ)→L[ℝ](ℝ×ℝ) :=
  isoWeldScale • rawCornerSquareDerivative true q

theorem actual_scaled_square_hasFDerivAt (q : ℝ×ℝ) :
    HasFDerivAt actualPillowScaledSquare (actualPillowSquareDerivative q) q := by
  have h := (actual_raw_corner_square_hasFDerivAt true q).const_smul isoWeldScale
  unfold actualPillowSquareDerivative
  convert h using 1
  funext z
  apply Prod.ext <;> simp [actualPillowScaledSquare,unfoldedCornerSquare,
    cornerScale,rawCornerSquare,sheetSign]

theorem actual_scaled_square_abs_det (q : ℝ×ℝ) :
    |(actualPillowSquareDerivative q).det|=4*isoWeldScale^2*cornerNormSq q := by
  let D := rawCornerSquareDerivative true q
  have hDet : (actualPillowSquareDerivative q).det=isoWeldScale^2*D.det := by
    rw [actual_planar_linear_det,actual_planar_linear_det D]
    change ((isoWeldScale • D) (1,0)).1*((isoWeldScale • D) (0,1)).2-
      ((isoWeldScale • D) (0,1)).1*((isoWeldScale • D) (1,0)).2=_
    simp [smul_eq_mul]
    ring
  rw [hDet,abs_mul,abs_of_nonneg (sq_nonneg _),actual_raw_corner_square_abs_det]
  ring

theorem actual_pillow_square_weight_is_native (q : ℝ×ℝ) :
    |(actualPillowSquareDerivative q).det| * actualIsoCapAreaWeight (actualPillowScaledSquare q)
      = actualPillowCapWeightSq (cornerNormSq q) := by
  rw [actual_scaled_square_abs_det,actualIsoCapAreaWeight,actualIsoBackRadius,actual_scaled_square_radius,
    mul_div_cancel_left₀ _ isoWeldScale_pos.ne',actualPillowCapWeightSq]

theorem actual_pillow_cap_disk_measurable : MeasurableSet ActualPillowCapDisk := by
  have h : Continuous cornerNormSq := by unfold cornerNormSq; fun_prop
  exact (isClosed_le h continuous_const).measurableSet

private theorem actual_pillow_native_half_measurable (side : Bool) :
    MeasurableSet (pillowNativeHalf side) := by
  have h : Continuous (fun q : ℝ×ℝ => q.1) := continuous_fst
  cases side
  · exact actual_pillow_cap_disk_measurable.inter (isOpen_lt h continuous_const).measurableSet
  · exact actual_pillow_cap_disk_measurable.inter (isOpen_lt continuous_const h).measurableSet

theorem actual_scaled_square_measurable : Measurable actualPillowScaledSquare :=
  (continuous_iff_continuousAt.mpr (fun x=>(actual_scaled_square_hasFDerivAt x).continuousAt)).measurable

theorem actual_each_angular_branch_area_transport (side : Bool) :
    Measure.map actualPillowScaledSquare
      ((volume.restrict (pillowNativeHalf side)).withDensity
        (fun q=>ENNReal.ofReal (actualPillowCapWeightSq (cornerNormSq q))))=actualIsoCapArea := by
  have he := actual_chart_pushforward_withDensity_by_Jacobian (pillowNativeHalf side)
    (actual_pillow_native_half_measurable side) actualPillowScaledSquare actual_scaled_square_measurable
    (actual_pillow_scaled_square_injOn_half side) actualPillowSquareDerivative
    (fun q _=>(actual_scaled_square_hasFDerivAt q).hasFDerivWithinAt)
    (fun q=>ENNReal.ofReal (actualPillowCapWeightSq (cornerNormSq q)))
    (fun w=>ENNReal.ofReal (actualIsoCapAreaWeight w)) (fun q _=>by
      rw [←ENNReal.ofReal_mul (abs_nonneg _),actual_pillow_square_weight_is_native])
  rw [actual_native_half_square_image side] at he
  have hS :
      (ActualIsoCapDisc ∩ polarCoord.source) =ᵐ[(volume : Measure (ℝ×ℝ))] ActualIsoCapDisc := by
    filter_upwards [polarCoord_source_ae_eq_univ] with w hw
    have hh : w∈polarCoord.source := hw.mpr (mem_univ w)
    exact ⟨fun h=>h.1,fun h=>⟨h,hh⟩⟩
  rw [Measure.restrict_congr_set hS] at he
  exact he

theorem actual_pillow_scaled_square_doubles_iso_area :
    Measure.map actualPillowScaledSquare actualPillowLiftCapArea =
      (2:ℝ≥0∞) • actualIsoCapArea := by
  have hNull : (volume : Measure (ℝ×ℝ)) {q | q.1=0}=0 := by
    have he : {q : ℝ×ℝ | q.1=0}=({0}:Set ℝ) ×ˢ (univ : Set ℝ) := by ext q; simp
    rw [he]
    change ((volume : Measure ℝ).prod volume) (({0}:Set ℝ) ×ˢ (univ : Set ℝ))=0
    rw [Measure.prod_prod,measure_singleton,zero_mul]
  have hAE : ∀ᵐ q : ℝ×ℝ ∂volume, q.1≠0 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using hNull
  have hUnion :
      pillowNativeHalf true ∪ pillowNativeHalf false =ᵐ[(volume : Measure (ℝ×ℝ))] ActualPillowCapDisk := by
    filter_upwards [hAE] with q hq
    constructor
    · rintro (h|h)
      · exact h.1
      · exact h.1
    · intro h
      rcases lt_or_gt_of_ne hq with hn|hp
      · exact Or.inr ⟨h,hn⟩
      · exact Or.inl ⟨h,hp⟩
  have hDis : Disjoint (pillowNativeHalf true) (pillowNativeHalf false) :=
    Set.disjoint_left.mpr (fun q hp hn => lt_asymm (show 0<q.1 from hp.2) (show q.1<0 from hn.2))
  have hR := Measure.restrict_union (μ:=(volume : Measure (ℝ×ℝ))) hDis
    (actual_pillow_native_half_measurable false)
  rw [Measure.restrict_congr_set hUnion] at hR
  unfold actualPillowLiftCapArea
  rw [hR,withDensity_add_measure,Measure.map_add _ _ actual_scaled_square_measurable,
    actual_each_angular_branch_area_transport true,actual_each_angular_branch_area_transport false]
  exact (two_smul ℝ≥0∞ actualIsoCapArea).symm

#print axioms actual_scaled_square_angle_doubles
#print axioms actual_native_half_square_image
#print axioms actual_pillow_scaled_square_injOn_half
#print axioms actual_scaled_square_abs_det
#print axioms actual_pillow_square_weight_is_native
#print axioms actual_each_angular_branch_area_transport
#print axioms actual_pillow_scaled_square_doubles_iso_area
end SAQG.Full.Gravity.ProductScreen
