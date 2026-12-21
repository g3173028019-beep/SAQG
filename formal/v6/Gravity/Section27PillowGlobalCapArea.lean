import Gravity.Section27PillowMeasureWeight
import Gravity.Section27PillowCoverDistances

/-! Arbitrary angular area through the corrected physical torus cap and
the literal translated normalized Haar fundamental cell. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
open Set MeasureTheory
open scoped ENNReal
open SAQG.Gravity.Section27Fourier
namespace SAQG.Full.Gravity.ProductScreen

local instance pillowCapHaarCircleVolume : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance pillowCapHaarBorel : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance pillowCapHaarBorelSpace : BorelSpace FourCoreScreen := ⟨rfl⟩

def pillowCapHaarCentre (v : Bool×Bool) : ℝ×ℝ :=
  (pillowCornerCentreCoord v.1,pillowCornerCentreCoord v.2)

def pillowCapHaarChart (v : Bool×Bool) : (ℝ×ℝ)→(ℝ×ℝ) :=
  pillowSignedChart (pillowCapHaarCentre v) true (decide (v.1=v.2))

private theorem parity_eq_cap_sign (v : Bool×Bool) :
    pillowCornerParity v=sheetSign (decide (v.1=v.2)) := by
  rcases v with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [pillowCornerParity,sheetSign]

theorem actual_pillow_cap_haar_chart_coordinates (v : Bool×Bool) (q : ℝ×ℝ) :
    pillowCapHaarChart v q=
      ((pillowCapHaarCentre v).1+q.1/32,
        (pillowCapHaarCentre v).2+pillowCornerParity v*q.2/32) := by
  unfold pillowCapHaarChart
  rw [pillow_signed_chart_coordinates,←parity_eq_cap_sign]
  norm_num [sheetSign]

private theorem pair_norm_complex (q : ℝ×ℝ) :
    Complex.normSq (⟨q.1,q.2⟩ : ℂ)=cornerNormSq q := by
  simp [Complex.normSq_apply,cornerNormSq,pow_two]

theorem actual_pillow_cap_haar_chart_wrap (v : Bool×Bool) (q : ℝ×ℝ) :
    pillowWrapPair (pillowCapHaarChart v q)=wrap (pillowOrientedPlane v ⟨q.1,q.2⟩) := by
  change wrap ![(pillowCapHaarChart v q).1,(pillowCapHaarChart v q).2]=_
  rw [actual_pillow_cap_haar_chart_coordinates]
  rfl

theorem actual_pillow_disk_radius_squared :
    isothermalRadius 4/isoWeldScale=resolvedCutoffSquare := by
  rw [actual_cap_isothermal_radius_weld_collar 4 (by norm_num),mul_div_cancel_left₀ _ isoWeldScale_pos.ne']
  rfl

private theorem cap_small (q : ℝ×ℝ) (h : q∈ActualPillowCapDisk) :
    |q.1|<16 ∧ |q.2|<16 := by
  have hp : 0≤concreteWeldRadius 4 := by
    have e := concreteWeldRadius_increasing.monotone (show (0:ℝ)≤4 by norm_num)
    rwa [concreteWeldRadius_interior 0 (by norm_num)] at e
  have h49 : resolvedCutoffSquare≤(7:ℝ)^2 :=
    (sq_le_sq₀ hp (by norm_num)).2 concreteWeldRadius_outer_bound
  have le := (show cornerNormSq q ≤ isothermalRadius 4/isoWeldScale from h)
  rw [actual_pillow_disk_radius_squared] at le
  have B := le.trans h49
  change q.1^2+q.2^2≤(7:ℝ)^2 at B
  constructor
  · apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    nlinarith only [B,sq_nonneg q.2]
  · apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    nlinarith only [B,sq_nonneg q.1]

private theorem cap_affine_disk_inside_haar_cell (v : Bool×Bool) :
    pillowCapHaarChart v '' ActualPillowCapDisk ⊆ pillowHaarCell (pillowCapHaarCentre v) := by
  rintro _ ⟨q,hq,rfl⟩
  have h := cap_small q hq
  have h₂ : |pillowCornerParity v*q.2|<16 := by
    rcases v with ⟨a,b⟩
    cases a <;> cases b <;> simpa [pillowCornerParity,sheetSign] using h.2
  rw [actual_pillow_cap_haar_chart_coordinates]
  change ((pillowCapHaarCentre v).1-1/2< (pillowCapHaarCentre v).1+q.1/32 ∧
    (pillowCapHaarCentre v).1+q.1/32≤(pillowCapHaarCentre v).1+1/2) ∧
    ((pillowCapHaarCentre v).2-1/2<(pillowCapHaarCentre v).2+pillowCornerParity v*q.2/32 ∧
      (pillowCapHaarCentre v).2+pillowCornerParity v*q.2/32≤(pillowCapHaarCentre v).2+1/2)
  exact ⟨⟨by linarith [(abs_lt.mp h.1).1],by linarith [(abs_lt.mp h.1).2]⟩,
    ⟨by linarith [(abs_lt.mp h₂).1],by linarith [(abs_lt.mp h₂).2]⟩⟩

private theorem local_dist (v : Bool×Bool) (q : ℝ×ℝ)
    (h : q∈ActualPillowCapDisk) :
    actual_corner_dist_sq 8 8 v.1 v.2 (pillowFlatTorusCover
      (pillowWrapPair (pillowCapHaarChart v q)))=cornerNormSq q := by
  rw [actual_pillow_cap_haar_chart_wrap]
  have hq : Complex.normSq (⟨q.1,q.2⟩ : ℂ)≤resolvedCutoffSquare := by
    rw [pair_norm_complex,←actual_pillow_disk_radius_squared]
    exact h
  exact (actual_pillow_native_old_own_distance v ⟨q.1,q.2⟩ hq).trans (pair_norm_complex q)

theorem actual_pillow_cap_old_preimage_in_cell (v : Bool×Bool) (p : ℝ×ℝ)
    (h : p∈pillowHaarCell (pillowCapHaarCentre v)) :
    pillowWrapPair p∈pillowOldCapPreimage v ↔ p∈pillowCapHaarChart v '' ActualPillowCapDisk := by
  constructor
  · intro hp
    let c := pillowCapHaarCentre v
    let q := (32*(p.1-c.1),pillowCornerParity v*(32*(p.2-c.2)))
    have h₁ : |p.1-c.1|≤1/2 := abs_le.mpr ⟨by linarith [h.1.1],by linarith [h.1.2]⟩
    have h₂ : |p.2-c.2|≤1/2 := abs_le.mpr ⟨by linarith [h.2.1],by linarith [h.2.2]⟩
    have k : pillowCornerDistSq v p≤resolvedCutoffSquare := by
      have hp' : actual_corner_dist_sq 8 8 v.1 v.2 (pillowFlatTorusCover
        (wrap ![p.1,p.2]))≤resolvedCutoffSquare := hp
      rw [←actual_pillow_flat_old_corner_dist_from_plane v ![p.1,p.2]] at hp'
      exact hp'
    change (pillowAxialDistance (p.1-c.1))^2+(pillowAxialDistance (p.2-c.2))^2≤_ at k
    rw [pillow_axial_distance_near_origin _ h₁,pillow_axial_distance_near_origin _ h₂,
      mul_pow,mul_pow,sq_abs,sq_abs] at k
    refine ⟨q,?_,?_⟩
    · change (32*(p.1-c.1))^2+(pillowCornerParity v*(32*(p.2-c.2)))^2≤_
      rw [actual_pillow_disk_radius_squared,mul_pow,mul_pow,pillow_corner_parity_sq,one_mul,mul_pow]
      exact k
    · rw [actual_pillow_cap_haar_chart_coordinates]
      apply Prod.ext
      · change c.1+32*(p.1-c.1)/32=p.1
        ring
      · change c.2+pillowCornerParity v*(pillowCornerParity v*(32*(p.2-c.2)))/32=p.2
        rw [←mul_assoc,←pow_two,pillow_corner_parity_sq,one_mul]
        ring
  · rintro ⟨q,hq,rfl⟩
    change actual_corner_dist_sq 8 8 v.1 v.2 (pillowFlatTorusCover
      (pillowWrapPair (pillowCapHaarChart v q)))≤resolvedCutoffSquare
    rw [local_dist v q hq,←actual_pillow_disk_radius_squared]
    exact hq

theorem actual_pillow_cap_haar_branch_readback (v : Bool×Bool) (q : ℝ×ℝ)
    (h : q∈ActualPillowCapDisk) :
    actualPillowPhysicalCover (pillowWrapPair (pillowCapHaarChart v q))=
      actualRegisteredPillowCapPoint v q := by
  rw [actual_pillow_cap_haar_chart_wrap]
  have hq : Complex.normSq (⟨q.1,q.2⟩ : ℂ)≤resolvedCutoffSquare := by
    rw [pair_norm_complex,←actual_pillow_disk_radius_squared]
    exact h
  exact actual_pillow_native_branch_map v ⟨q.1,q.2⟩ hq

theorem original_actual_pillow_torus_cap_pushforward (v : Bool×Bool) :
    Measure.map actualPillowPhysicalCover (actualPillowWeightedHaar.restrict (pillowOldCapPreimage v)) =
      (ENNReal.ofReal (1/1024)*2) • concreteCapQuietArea v := by
  ext A hA
  let V := pillowOldCapPreimage v
  let S := ActualPillowCapDisk
  let f := pillowCapHaarChart v
  let C := pillowHaarCell (pillowCapHaarCentre v)
  let F := actualPillowPhysicalCover
  let Z := F ⁻¹' A
  let t := fun p=>ENNReal.ofReal (actualPillowTorusQuietWeight p)
  let g := fun q=>ENNReal.ofReal (actualPillowCapWeightSq (cornerNormSq q))
  have hZ : MeasurableSet Z := actual_pillow_physical_cover_measurable hA
  have hV : MeasurableSet V := actual_pillow_old_cap_preimage_measurable v
  have hC : MeasurableSet C := pillow_haar_cell_measurable _
  have hS : IsCompact S := by
    apply (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-16:ℝ) 16 ×ˢ Icc (-16:ℝ) 16)).of_isClosed_subset
      (isClosed_le (show Continuous cornerNormSq by unfold cornerNormSq; fun_prop) continuous_const)
    intro q hq
    have h := cap_small q hq
    exact ⟨abs_le.mp h.1.le,abs_le.mp h.2.le⟩
  have hf : Continuous f :=
    (pillowSignedChartLinear true (decide (v.1=v.2))).continuous.const_add _
  have hI : MeasurableSet (f '' S) := (hS.image hf).measurableSet
  rw [Measure.map_apply actual_pillow_physical_cover_measurable hA,Measure.restrict_apply hZ,
    actualPillowWeightedHaar,withDensity_apply _ (hZ.inter hV),←lintegral_indicator (hZ.inter hV),
    actual_pillow_haar_cell_lintegral _ (pillowCapHaarCentre v)]
  have hCW : (∫⁻ p in C,(Z∩V).indicator t (pillowWrapPair p)) =
      ∫⁻ p in f '' S,Z.indicator t (pillowWrapPair p) := by
    rw [←lintegral_indicator hC,←lintegral_indicator hI]
    apply lintegral_congr
    intro p
    by_cases hp : p∈C
    · rw [indicator_of_mem hp]
      have h := (actual_pillow_cap_old_preimage_in_cell v p hp)
      by_cases hF : p∈f '' S
      · rw [indicator_of_mem hF]
        by_cases hz : pillowWrapPair p∈Z
        · rw [indicator_of_mem (show pillowWrapPair p∈Z∩V from ⟨hz,h.mpr hF⟩),indicator_of_mem hz]
        · rw [indicator_of_notMem (show pillowWrapPair p∉Z∩V from fun hk=>hz hk.1),indicator_of_notMem hz]
      · rw [indicator_of_notMem hF,
          indicator_of_notMem (show pillowWrapPair p∉Z∩V from fun hk=>hF (h.mp hk.2))]
    · rw [indicator_of_notMem hp,
        indicator_of_notMem (show p∉f '' S from
          fun hz=>hp (cap_affine_disk_inside_haar_cell v hz))]
  rw [hCW]
  change (∫⁻ p in pillowSignedChart (pillowCapHaarCentre v) true (decide (v.1=v.2)) '' S,
    Z.indicator t (pillowWrapPair p))=_
  rw [actual_pillow_lintegral_signed_affine_image _ _ _ actual_pillow_cap_disk_measurable]
  have hBranch :
      (∫⁻ q in S,Z.indicator t (pillowWrapPair (f q))) =
      Measure.map (actualRegisteredPillowCapPoint v) actualPillowLiftCapArea A := by
    have hpre := (actual_registered_pillow_cap_measurable v) hA
    rw [Measure.map_apply (actual_registered_pillow_cap_measurable v) hA,
      actualPillowLiftCapArea,withDensity_apply _ hpre,Measure.restrict_restrict hpre]
    rw [←Measure.restrict_restrict hpre,←lintegral_indicator hpre]
    apply setLIntegral_congr_fun actual_pillow_cap_disk_measurable
    intro q hq
    have ho := local_dist v q hq
    have hVq : pillowWrapPair (f q)∈V := by
      change actual_corner_dist_sq 8 8 v.1 v.2 (pillowFlatTorusCover
        (pillowWrapPair (f q)))≤resolvedCutoffSquare
      rw [ho,←actual_pillow_disk_radius_squared]
      exact hq
    have hZq : F (pillowWrapPair (f q))=actualRegisteredPillowCapPoint v q :=
      actual_pillow_cap_haar_branch_readback v q hq
    change Z.indicator t (pillowWrapPair (f q))=(actualRegisteredPillowCapPoint v ⁻¹' A).indicator g q
    by_cases hb : actualRegisteredPillowCapPoint v q∈A
    · have hz : pillowWrapPair (f q)∈Z := by change F (pillowWrapPair (f q))∈A; rwa [hZq]
      rw [indicator_of_mem hz,indicator_of_mem (show q∈actualRegisteredPillowCapPoint v ⁻¹' A from hb)]
      change ENNReal.ofReal (actualPillowTorusQuietWeight (pillowWrapPair (f q)))=g q
      rw [actual_pillow_torus_weight_on_old_cap v _ hVq,ho]
    · have hz : pillowWrapPair (f q)∉Z := by change F (pillowWrapPair (f q))∉A; rwa [hZq]
      rw [indicator_of_notMem hz,indicator_of_notMem (show q∉actualRegisteredPillowCapPoint v ⁻¹' A from hb)]
  change ENNReal.ofReal (1/1024)*(∫⁻ q in S,Z.indicator t (pillowWrapPair (f q)))=_
  rw [hBranch,original_actual_angular_pillow_cap_measure_doubles,
    actual_total_quiet_area_restrict_to_registered_cap]
  simp only [smul_apply,smul_eq_mul,mul_assoc]

#print axioms actual_pillow_cap_old_preimage_in_cell
#print axioms actual_pillow_cap_haar_branch_readback
#print axioms original_actual_pillow_torus_cap_pushforward
end SAQG.Full.Gravity.ProductScreen
