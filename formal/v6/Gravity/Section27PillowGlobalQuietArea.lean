import Gravity.Section27PillowGlobalCapArea
import Gravity.Section27PillowGlobalFlatArea

/-! Exact weighted physical torus area, globally on the original
four-core screen: four genuine angular cap branches plus two copies of
each flat piece. Normalized Haar contributes 32⁻²; no symmetry condition
on the screen integrand, PDE hypothesis, or radial profile is needed. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
open Set MeasureTheory Function
open scoped ENNReal
open SAQG.Gravity.Section27Fourier
namespace SAQG.Full.Gravity.ProductScreen
open EdgeChart

local instance pillowGlobalHaarCircleVolume : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance pillowGlobalHaarBorel : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance pillowGlobalHaarBorelSpace : BorelSpace FourCoreScreen := ⟨rfl⟩

private theorem pillow_haar_partition :
    actualPillowWeightedHaar =
      Measure.sum (fun v=>actualPillowWeightedHaar.restrict (pillowOldCapPreimage v))+
        actualPillowWeightedHaar.restrict pillowOldExteriorPreimage := by
  let V := ⋃ v : Bool×Bool,pillowOldCapPreimage v
  let E := pillowOldExteriorPreimage
  have U : V∪E=Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    rcases actual_pillow_old_disk_or_exterior z with ⟨v,hv⟩|he
    · exact Or.inl (mem_iUnion.mpr ⟨v,hv⟩)
    · exact Or.inr he
  have hD : Disjoint V E := by
    apply Set.disjoint_left.mpr
    intro z hz he
    obtain ⟨v,hv⟩ := mem_iUnion.mp hz
    have he' : pillowFlatTorusCover z∈quietExterior := he
    have hill : resolvedCutoffSquare<actual_corner_dist_sq 8 8 v.1 v.2 (pillowFlatTorusCover z) :=
      mem_iInter.mp he' v
    have hv' : actual_corner_dist_sq 8 8 v.1 v.2 (pillowFlatTorusCover z)≤resolvedCutoffSquare := hv
    exact (not_lt_of_ge hv') hill
  have pD : Pairwise (Disjoint on pillowOldCapPreimage) := fun _ _ h=>actual_pillow_old_disks_disjoint h
  calc
    _ = actualPillowWeightedHaar.restrict (V∪E) := by rw [U,Measure.restrict_univ]
    _ = actualPillowWeightedHaar.restrict V+actualPillowWeightedHaar.restrict E :=
      Measure.restrict_union hD actual_pillow_old_exterior_preimage_measurable
    _ = _ := by rw [Measure.restrict_iUnion pD actual_pillow_old_cap_preimage_measurable]

theorem original_actual_pillow_global_quiet_area_pushforward :
    Measure.map actualPillowPhysicalCover actualPillowWeightedHaar =
      (ENNReal.ofReal (1/1024)*2) • actualFourCoreQuietArea := by
  let R := fun v=>actualPillowWeightedHaar.restrict (pillowOldCapPreimage v)
  have hm := actual_pillow_physical_cover_measurable
  rw [pillow_haar_partition,Measure.map_add _ _ hm,
    Measure.map_sum (m:=R) hm.aemeasurable]
  rw [original_actual_pillow_torus_flat_pushforward]
  ext A hA
  rw [add_apply,Measure.sum_apply _ hA,tsum_fintype]
  have hs : (∑ v : Bool×Bool,(Measure.map actualPillowPhysicalCover (R v)) A) =
      ∑ v : Bool×Bool,(((ENNReal.ofReal (1/1024)*2) : ℝ≥0∞) • concreteCapQuietArea v) A :=
    Finset.sum_congr rfl (fun v _=>congrArg (fun μ : Measure FourCoreScreen=>μ A)
        (original_actual_pillow_torus_cap_pushforward v))
  rw [hs]
  simp only [actualFourCoreQuietArea,add_apply,Measure.sum_apply _ hA,tsum_fintype,
    smul_apply,smul_eq_mul]
  rw [←Finset.mul_sum,mul_add]

theorem original_actual_pillow_global_quiet_area_double :
    (1024:ℝ≥0∞) • Measure.map actualPillowPhysicalCover actualPillowWeightedHaar =
      (2:ℝ≥0∞) • actualFourCoreQuietArea := by
  rw [original_actual_pillow_global_quiet_area_pushforward,smul_smul]
  congr 1
  have ht : (1024:ℝ≥0∞)=ENNReal.ofReal 1024 := by norm_num
  rw [←mul_assoc,ht,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1024)]
  norm_num

theorem original_actual_pillow_global_quiet_integral (b : FourCoreScreen→ℝ)
    (hb : Integrable b actualFourCoreQuietArea) :
    Integrable (b ∘ actualPillowPhysicalCover) actualPillowWeightedHaar ∧
      (∫ z,b (actualPillowPhysicalCover z) ∂actualPillowWeightedHaar)=
        (2/1024:ℝ)*(∫ p,b p ∂actualFourCoreQuietArea) := by
  have hm : Integrable b (Measure.map actualPillowPhysicalCover actualPillowWeightedHaar) := by
    rw [original_actual_pillow_global_quiet_area_pushforward]
    exact hb.smul_measure (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)).ne
  have hF := actual_pillow_physical_cover_measurable.aemeasurable
    (μ:=actualPillowWeightedHaar)
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hF).mp hm,?_⟩
  rw [←integral_map hF hm.aestronglyMeasurable,original_actual_pillow_global_quiet_area_pushforward,
    integral_smul_measure,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem original_actual_pillow_global_weighted_haar_integral (b : FourCoreScreen→ℝ)
    (hb : Integrable b actualFourCoreQuietArea) :
    (∫ z,actualPillowTorusQuietWeight z*b (actualPillowPhysicalCover z))=
      (2/1024:ℝ)*(∫ p,b p ∂actualFourCoreQuietArea) := by
  have H := (original_actual_pillow_global_quiet_integral b hb).2
  unfold actualPillowWeightedHaar at H
  rw [integral_withDensity_eq_integral_toReal_smul
    actual_pillow_torus_weight_continuous.measurable.ennreal_ofReal
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))
    (fun z=>b (actualPillowPhysicalCover z))] at H
  simp_rw [ENNReal.toReal_ofReal (actual_pillow_torus_weight_nonnegative _),smul_eq_mul] at H
  exact H

theorem actual_pillow_global_weight_wrap (x : Plane) :
    actualPillowTorusQuietWeight (wrap x)=actualPillowGlobalWeight (x 0,x 1) := by
  simp [actualPillowTorusQuietWeight,actualPillowGlobalWeight,pillow_profile_torus_wrap,pillowProfilePlane]

#print axioms original_actual_pillow_global_quiet_area_pushforward
#print axioms original_actual_pillow_global_quiet_area_double
#print axioms original_actual_pillow_global_quiet_integral
#print axioms original_actual_pillow_global_weighted_haar_integral
#print axioms actual_pillow_global_weight_wrap
end SAQG.Full.Gravity.ProductScreen
