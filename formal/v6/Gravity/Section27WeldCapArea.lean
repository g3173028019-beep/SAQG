import Gravity.Section27WeldJacobians
import Gravity.Section27WeldMeasureTransport

/-! Genuine cap-side area transport to the open old-coordinate weld
annulus. Its density is exactly 1/(4 |Z|), the same Jacobian-weighted
density as the signed flat sheet branch. Both restrictions refer to the
actual cap and old-chart image, not abstract coordinate carriers. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
open Set Topology MeasureTheory
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen

local instance weldCapAreaBorelMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance weldCapAreaBorelSpace : BorelSpace FourCoreScreen := ⟨rfl⟩

def NativeCapWeldBand : Set (ℝ×ℝ) :=
  {z | cornerRad z∈Ioc (3:ℝ) 4}

def OldInnerWeldBand : Set (ℝ×ℝ) :=
  {Z | cornerRad Z∈Ioc weldAnnulusLower resolvedCutoffSquare}

theorem actual_corner_radius_continuous : Continuous cornerRad := by
  unfold cornerRad cornerNormSq
  fun_prop

theorem actual_native_cap_weld_band_measurable : MeasurableSet NativeCapWeldBand :=
  actual_corner_radius_continuous.measurable measurableSet_Ioc

theorem actual_old_inner_weld_band_measurable : MeasurableSet OldInnerWeldBand :=
  actual_corner_radius_continuous.measurable measurableSet_Ioc

theorem actual_native_cap_weld_band_inside_disk : NativeCapWeldBand⊆capAreaDisk := by
  intro z hz
  have hr : cornerRad z≤4 := hz.2
  have he : (cornerRad z)^2=cornerNormSq z := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  change cornerNormSq z≤(4:ℝ)^2
  rw [←he]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2

private theorem weld_sigma_nonneg (r : ℝ) (hr : 0≤r) : 0≤concreteWeldRadius r := by
  have he := concreteWeldRadius_increasing.monotone hr
  rwa [concreteWeldRadius_interior 0 (by norm_num)] at he

theorem actual_cap_weld_image_exact_inner_band :
    actual_cap_disk_weld '' NativeCapWeldBand = OldInnerWeldBand := by
  ext Z
  constructor
  · rintro ⟨z,hz,rfl⟩
    change cornerRad (actual_cap_disk_weld z)∈Ioc weldAnnulusLower resolvedCutoffSquare
    rw [actual_cap_disk_weld_radius]
    refine ⟨?_,?_⟩
    · exact (sq_lt_sq₀ (weld_sigma_nonneg 3 (by norm_num))
        (weld_sigma_nonneg _ (Real.sqrt_nonneg _))).2 (concreteWeldRadius_increasing hz.1)
    · exact pow_le_pow_left₀ (weld_sigma_nonneg _ (Real.sqrt_nonneg _))
        (concreteWeldRadius_increasing.monotone hz.2) 2
  · intro hZ
    have hZ_closed : cornerNormSq Z≤resolvedCutoffSquare^2 := by
      have he : (cornerRad Z)^2=cornerNormSq Z := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [←he]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hZ.2 2
    let Z' : CornerDisc resolvedCutoffSquare := ⟨Z,hZ_closed⟩
    let z := actual_cap_disk_to_old_corner_homeomorphism.symm Z'
    have he : actual_cap_disk_weld z.val=Z :=
      congrArg Subtype.val (actual_cap_disk_to_old_corner_homeomorphism.apply_symm_apply Z')
    have hRad : cornerRad z.val≤4 := (Real.sqrt_le_iff).2 ⟨by norm_num,z.property⟩
    have hInn : 3<cornerRad z.val := by
      have hh : weldAnnulusLower < cornerRad (actual_cap_disk_weld z.val) := he ▸ hZ.1
      rw [actual_cap_disk_weld_radius] at hh
      apply concreteWeldRadius_increasing.lt_iff_lt.mp
      exact (sq_lt_sq₀ (weld_sigma_nonneg 3 (by norm_num))
        (weld_sigma_nonneg _ (Real.sqrt_nonneg _))).1 hh
    exact ⟨z.val,⟨hInn,hRad⟩,he⟩

def OldInnerWeldArea : Measure (ℝ×ℝ) :=
  (volume.restrict OldInnerWeldBand).withDensity (fun Z=>ENNReal.ofReal (oldWeldChartWeight Z))

theorem actual_native_cap_area_transports_to_inner_old_band :
    Measure.map actual_cap_disk_weld
      ((volume.restrict NativeCapWeldBand).withDensity (fun z=>ENNReal.ofReal (concreteCapAreaWeight z))) =
        OldInnerWeldArea := by
  have hi : Set.InjOn actual_cap_disk_weld NativeCapWeldBand := by
    intro z hz w hw h
    let z' : CornerDisc 4 := ⟨z,actual_native_cap_weld_band_inside_disk hz⟩
    let w' : CornerDisc 4 := ⟨w,actual_native_cap_weld_band_inside_disk hw⟩
    have he : actual_cap_disk_to_old_corner_homeomorphism z' =
        actual_cap_disk_to_old_corner_homeomorphism w' := Subtype.ext h
    exact congrArg Subtype.val (actual_cap_disk_to_old_corner_homeomorphism.injective he)
  have h := actual_chart_pushforward_withDensity_by_Jacobian NativeCapWeldBand
    actual_native_cap_weld_band_measurable actual_cap_disk_weld actual_cap_disk_weld_continuous.measurable
    hi capCollarDerivative (fun z hz=>(actual_cap_weld_hasFDerivAt z hz.1).hasFDerivWithinAt)
    (fun z=>ENNReal.ofReal (concreteCapAreaWeight z)) (fun Z=>ENNReal.ofReal (oldWeldChartWeight Z))
    (fun z hz=>by rw [←ENNReal.ofReal_mul (abs_nonneg _),actual_cap_area_weld_balance z hz.1])
  rwa [actual_cap_weld_image_exact_inner_band] at h

def actualWeldOldRegion (v : Bool×Bool) (B : Set (ℝ×ℝ)) : Set FourCoreScreen :=
  Subtype.val '' {p : ActualWeldOpen v | (actual_weld_annulus_chart v p).val∈B}

theorem actual_weld_old_region_measurable (v : Bool×Bool) {B : Set (ℝ×ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (actualWeldOldRegion v B) := by
  exact (MeasurableEmbedding.subtype_coe (actual_weld_open_is_open v).measurableSet).measurableSet_image.mpr
    ((continuous_subtype_val.comp (actual_weld_annulus_chart v).continuous).measurable hB)

theorem actual_cap_weld_band_preimage (v : Bool×Bool) (B : Set (ℝ×ℝ)) :
    capCartesianToScreen v ⁻¹' actualWeldOldRegion v B ∩ capAreaDisk =
      actual_cap_disk_weld ⁻¹' B ∩ NativeCapWeldBand := by
  ext z
  constructor
  · rintro ⟨hreg,hd⟩
    obtain ⟨p,hp,he⟩ := hreg
    have hcut : actual_corner_dist_sq 8 8 v.1 v.2 p.val≤resolvedCutoffSquare :=
      he ▸ actual_cartesian_cap_lands_in_its_patch v z
    have hfor : ((actual_four_core_screen_chart v.1 v.2) ⟨p.val,hcut⟩).val=z := by
      have hQ : (⟨p.val,hcut⟩ : ResolvedCornerPatch v.1 v.2) =
          (actual_four_core_screen_chart v.1 v.2).symm (clampCap z) := Subtype.ext he
      rw [hQ,Homeomorph.apply_symm_apply,actual_clamp_cap_is_exact z hd]
    have hChart := actual_weld_chart_agrees_with_native_cap v p hcut
    rw [hfor] at hChart
    have hp' : actual_cap_disk_weld z∈B := by
      rw [←hChart]
      exact hp
    refine ⟨hp',?_⟩
    have hR : cornerRad z≤4 := (Real.sqrt_le_iff).2 ⟨by norm_num,hd⟩
    have hLow : weldAnnulusLower < cornerRad (actual_cap_disk_weld z) := by
      have ht := actual_extended_old_chart_radius v (intoExtendedCorner v p)
      have ht' : cornerRad (actual_weld_annulus_chart v p).val=
          actual_corner_dist_sq 8 8 v.1 v.2 p.val := ht
      rw [hChart] at ht'
      exact ht' ▸ p.property.1
    rw [actual_cap_disk_weld_radius] at hLow
    have h3 := concreteWeldRadius_increasing.lt_iff_lt.mp
      ((sq_lt_sq₀ (weld_sigma_nonneg 3 (by norm_num))
        (weld_sigma_nonneg _ (Real.sqrt_nonneg _))).1 hLow)
    exact ⟨h3,hR⟩
  · rintro ⟨hz,hV⟩
    have hd := actual_native_cap_weld_band_inside_disk hV
    refine ⟨?_,hd⟩
    have hOld : actual_cap_disk_weld z∈OldInnerWeldBand := by
      rw [←actual_cap_weld_image_exact_inner_band]
      exact ⟨z,hV,rfl⟩
    have hcut : capCartesianToScreen v z∈actualQuietCapPatch v :=
      actual_cartesian_cap_lands_in_its_patch v z
    have hDist : actual_corner_dist_sq 8 8 v.1 v.2 (capCartesianToScreen v z)=
        cornerRad (actual_cap_disk_weld z) := by
      have h := actual_cap_chart_old_distance v (clampCap z)
      change actual_corner_dist_sq 8 8 v.1 v.2 (capCartesianToScreen v z)=_ at h
      rw [actual_clamp_cap_is_exact z hd] at h
      rw [h,actual_cap_disk_weld_radius]
    have hW : capCartesianToScreen v z∈ActualWeldOpen v := by
      change actual_corner_dist_sq 8 8 v.1 v.2 (capCartesianToScreen v z)∈
        Ioo weldAnnulusLower weldAnnulusUpper
      rw [hDist]
      exact ⟨hOld.1,hOld.2.trans_lt actual_cutoff_strictly_in_weld_annulus.2⟩
    let p : ActualWeldOpen v := ⟨capCartesianToScreen v z,hW⟩
    have hChart := actual_weld_chart_agrees_with_native_cap v p hcut
    have hZ : ((actual_four_core_screen_chart v.1 v.2) ⟨p.val,hcut⟩).val=z := by
      change ((actual_four_core_screen_chart v.1 v.2)
        ((actual_four_core_screen_chart v.1 v.2).symm (clampCap z))).val=z
      rw [Homeomorph.apply_symm_apply,actual_clamp_cap_is_exact z hd]
    refine ⟨p,?_,rfl⟩
    rw [hZ] at hChart
    change (actual_weld_annulus_chart v p).val∈B
    rw [hChart]
    exact hz

theorem actual_quiet_cap_contribution_in_old_weld_chart (v : Bool×Bool) {B : Set (ℝ×ℝ)}
    (hB : MeasurableSet B) :
    concreteCapQuietArea v (actualWeldOldRegion v B)=OldInnerWeldArea B := by
  have hR := actual_weld_old_region_measurable v hB
  have hf := (actual_cap_cartesian_to_screen_continuous v).measurable
  have hw := actual_cap_disk_weld_continuous.measurable
  rw [concreteCapQuietArea,Measure.map_apply hf hR,capAreaCartesian,
    withDensity_apply _ (hf hR),Measure.restrict_restrict (hf hR),
    actual_cap_weld_band_preimage v B]
  rw [←actual_native_cap_area_transports_to_inner_old_band,Measure.map_apply hw hB,
    withDensity_apply _ (hw hB),Measure.restrict_restrict (hw hB)]

#print axioms actual_cap_weld_image_exact_inner_band
#print axioms actual_native_cap_area_transports_to_inner_old_band
#print axioms actual_cap_weld_band_preimage
#print axioms actual_quiet_cap_contribution_in_old_weld_chart
end SAQG.Full.Gravity.ProductScreen
