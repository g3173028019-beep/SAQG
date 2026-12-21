import Gravity.Section27PillowHaarFaces

/-! Push forward the actual flat complement through the literal four
Haar quadrants. Each of the two selected native sheets occurs twice. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped ENNReal
open SAQG.Gravity.Section27Fourier
namespace SAQG.Full.Gravity.ProductScreen
open EdgeChart LocalPoincare

local instance pillowFlatHaarCircleVolume : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance pillowFlatHaarBorel : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance pillowFlatHaarBorelSpace : BorelSpace FourCoreScreen := ⟨rfl⟩

private theorem strict_box_in_box : strictFlatBox ⊆ flatAreaBox :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

private theorem actual_flat_face_lintegral (v : Bool×Bool) (A : Set FourCoreScreen)
    (hA : MeasurableSet A) :
    let Z := actualPillowPhysicalCover ⁻¹' A
    let t := fun p=>ENNReal.ofReal (actualPillowTorusQuietWeight p)
    (∫⁻ p in pillowHaarFace v,(Z∩pillowOldExteriorPreimage).indicator t (pillowWrapPair p)) =
      ENNReal.ofReal (1/1024)*concreteFlatQuietArea (pillowHaarSheet v) A := by
  intro Z t
  let s := pillowHaarSheet v
  let f := pillowHaarFaceChart v
  let E := pillowOldExteriorPreimage
  let U := concreteFlatSheet s ⁻¹' A∩flatAreaExterior s
  let W : (ℝ×ℝ)→ℝ≥0∞ := fun _=>1
  have hU : MeasurableSet U :=
    ((actual_concrete_flat_sheet_continuous s).measurable hA).inter
      (actual_flat_exterior_measurable s)
  have hB : MeasurableSet strictFlatBox := measurableSet_Ioo.prod measurableSet_Ioo
  rw [←actual_haar_face_is_affine_strict_box]
  change (∫⁻ p in pillowSignedChart (sheetSign v.1/4,sheetSign v.2/4) v.1 v.2 '' strictFlatBox,
    (Z∩E).indicator t (pillowWrapPair p))=_
  rw [actual_pillow_lintegral_signed_affine_image _ _ _ hB]
  change ENNReal.ofReal (1/1024)*(∫⁻ q in strictFlatBox,(Z∩E).indicator t (pillowWrapPair (f q)))=_
  have hI : (∫⁻ q in strictFlatBox,(Z∩E).indicator t (pillowWrapPair (f q))) =
      ∫⁻ q in strictFlatBox,U.indicator W q := by
    apply setLIntegral_congr_fun hB
    intro q hq
    have hbox := strict_box_in_box hq
    have hOld := actual_pillow_haar_face_flat_readback v q hbox
    have hExterior : pillowWrapPair (f q)∈E ↔ q∈flatAreaExterior s := by
      change pillowFlatTorusCover (pillowWrapPair (f q))∈quietExterior ↔
        q∈flatAreaBox ∩ ⋂ j : Bool×Bool,
          {z | resolvedCutoffSquare<actual_corner_dist_sq 8 8 j.1 j.2 (concreteFlatSheet s z)}
      rw [hOld]
      constructor
      · intro hh
        exact ⟨hbox,mem_iInter.mpr (fun j=>mem_iInter.mp hh j)⟩
      · intro hh
        exact mem_iInter.mpr (fun j=>mem_iInter.mp hh.2 j)
    change (Z∩E).indicator t (pillowWrapPair (f q))=U.indicator W q
    by_cases hu : q∈flatAreaExterior s
    · have hE : pillowWrapPair (f q)∈E := hExterior.mpr hu
      have hPhys : actualPillowPhysicalCover (pillowWrapPair (f q))=concreteFlatSheet s q :=
        (actual_pillow_exterior_unchanged_physical ![(f q).1,(f q).2] hE).trans hOld
      by_cases hqA : concreteFlatSheet s q∈A
      · have hZ : pillowWrapPair (f q)∈Z := by
          change actualPillowPhysicalCover (pillowWrapPair (f q))∈A
          rwa [hPhys]
        rw [indicator_of_mem (show pillowWrapPair (f q)∈Z∩E from ⟨hZ,hE⟩),
          indicator_of_mem (show q∈U from ⟨hqA,hu⟩)]
        change ENNReal.ofReal (actualPillowTorusQuietWeight (pillowWrapPair (f q)))=1
        rw [actual_pillow_torus_weight_on_old_exterior _ hE,ENNReal.ofReal_one]
      · have hZ : pillowWrapPair (f q)∉Z := by
          change actualPillowPhysicalCover (pillowWrapPair (f q))∉A
          rwa [hPhys]
        rw [indicator_of_notMem (show pillowWrapPair (f q)∉Z∩E from fun e=>hZ e.1),
          indicator_of_notMem (show q∉U from fun e=>hqA e.1)]
    · rw [indicator_of_notMem (show pillowWrapPair (f q)∉Z∩E from
          fun h=>hu (hExterior.mp h.2)),
        indicator_of_notMem (show q∉U from fun h=>hu h.2)]
  rw [hI]
  have hArea : (∫⁻ q in strictFlatBox,U.indicator W q) = concreteFlatQuietArea s A := by
    rw [lintegral_indicator_const hU,one_mul,
      concreteFlatQuietArea,Measure.map_apply (actual_concrete_flat_sheet_continuous s).measurable hA,
      Measure.restrict_apply ((actual_concrete_flat_sheet_continuous s).measurable hA),
      Measure.restrict_apply hU]
    change (volume : Measure (ℝ×ℝ)) (U∩strictFlatBox)=volume U
    apply measure_congr
    filter_upwards [actual_flat_area_strict_box_ae s] with q h
    change ((q∈concreteFlatSheet s ⁻¹' A ∧ q∈flatAreaExterior s) ∧ q∈strictFlatBox) ↔
      (q∈concreteFlatSheet s ⁻¹' A ∧ q∈flatAreaExterior s)
    exact ⟨fun e=>e.1,fun e=>⟨e,(h.mpr e.2).1⟩⟩
  exact congrArg (fun x : ℝ≥0∞=>ENNReal.ofReal (1/1024)*x) hArea

private theorem sum_haar_faces_two_each (F : Bool→ℝ≥0∞) :
    (∑ v : Bool×Bool,F (pillowHaarSheet v))=(2:ℝ≥0∞)*(∑ s : Bool,F s) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change (F true+F false)+(F false+F true)=2*(F true+F false)
  rw [two_mul]
  ac_rfl

theorem original_actual_pillow_torus_flat_pushforward :
    Measure.map actualPillowPhysicalCover (actualPillowWeightedHaar.restrict pillowOldExteriorPreimage) =
      (ENNReal.ofReal (1/1024)*2) • Measure.sum concreteFlatQuietArea := by
  ext A hA
  let F := actualPillowPhysicalCover
  let Z := F ⁻¹' A
  let t := fun p=>ENNReal.ofReal (actualPillowTorusQuietWeight p)
  let E := pillowOldExteriorPreimage
  have hZ : MeasurableSet Z := actual_pillow_physical_cover_measurable hA
  have hE : MeasurableSet E := actual_pillow_old_exterior_preimage_measurable
  rw [Measure.map_apply actual_pillow_physical_cover_measurable hA,Measure.restrict_apply hZ,
    actualPillowWeightedHaar,withDensity_apply _ (hZ.inter hE),←lintegral_indicator (hZ.inter hE),
    actual_pillow_haar_cell_lintegral _ (0,0),
    ←setLIntegral_congr actual_haar_face_open_union_ae,
    lintegral_iUnion pillow_haar_face_measurable actual_haar_face_pairwise_disjoint,tsum_fintype]
  change (∑ v : Bool×Bool,∫⁻ p in pillowHaarFace v,(Z∩E).indicator t (pillowWrapPair p))=_
  have h : (∑ v : Bool×Bool,∫⁻ p in pillowHaarFace v,(Z∩E).indicator t (pillowWrapPair p)) =
      ∑ v : Bool×Bool,ENNReal.ofReal (1/1024)*concreteFlatQuietArea (pillowHaarSheet v) A :=
    Finset.sum_congr rfl (fun v _=>actual_flat_face_lintegral v A hA)
  rw [h]
  rw [←Finset.mul_sum,sum_haar_faces_two_each (fun s=>concreteFlatQuietArea s A),smul_apply,smul_eq_mul,Measure.sum_apply _ hA,
    tsum_fintype,mul_assoc]

#print axioms original_actual_pillow_torus_flat_pushforward
end SAQG.Full.Gravity.ProductScreen
