import Gravity.Section27PillowAffineHaar

/-! Piecewise identification of the original smooth torus multiplier
with the positive physical cap Jacobian and unit flat-sheet area. The
partition is from the original old disk/flat cut on the actual cover. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000
open Set MeasureTheory
open scoped ENNReal
open SAQG.Gravity.Section27Fourier
namespace SAQG.Full.Gravity.ProductScreen
open EdgeChart

local instance pillowWeightCircleVolume : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance pillowWeightBorel : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance pillowWeightBorelSpace : BorelSpace FourCoreScreen := ⟨rfl⟩

def pillowOldCapPreimage (v : Bool×Bool) : Set (UnitAddTorus (Fin 2)) :=
  pillowFlatTorusCover ⁻¹' actualQuietCapPatch v

def pillowOldExteriorPreimage : Set (UnitAddTorus (Fin 2)) :=
  pillowFlatTorusCover ⁻¹' quietExterior

theorem actual_pillow_old_cap_preimage_measurable (v : Bool×Bool) :
    MeasurableSet (pillowOldCapPreimage v) :=
  pillow_flat_torus_cover_continuous.measurable (actual_quiet_cap_patch_measurable v)

theorem actual_pillow_old_exterior_preimage_measurable :
    MeasurableSet pillowOldExteriorPreimage :=
  pillow_flat_torus_cover_continuous.measurable quietExterior_open.measurableSet

theorem actual_pillow_old_disk_or_exterior (z : UnitAddTorus (Fin 2)) :
    (∃ v : Bool×Bool,z∈pillowOldCapPreimage v) ∨ z∈pillowOldExteriorPreimage := by
  by_cases h : ∃ v : Bool×Bool,z∈pillowOldCapPreimage v
  · exact Or.inl h
  · refine Or.inr (mem_iInter.mpr ?_)
    intro v
    change resolvedCutoffSquare<actual_corner_dist_sq 8 8 v.1 v.2 (pillowFlatTorusCover z)
    exact lt_of_not_ge (fun hv=>h ⟨v,hv⟩)

theorem actual_pillow_old_disks_disjoint {v w : Bool×Bool} (h : v≠w) :
    Disjoint (pillowOldCapPreimage v) (pillowOldCapPreimage w) :=
  (actual_quiet_cap_patch_disjoint v w h).preimage _

theorem actual_pillow_profile_reads_old_distance (f : ℝ→ℝ)
    (v : Bool×Bool) (z : UnitAddTorus (Fin 2)) :
    pillowProfileTorus f v z =
      f (actual_corner_dist_sq 8 8 v.1 v.2 (pillowFlatTorusCover z)) := by
  obtain ⟨x,rfl⟩ := wrap_surjective z
  rw [pillow_profile_torus_wrap,pillowProfilePlane,actual_pillow_flat_old_corner_dist_from_plane]

private theorem correction_zero_at_old_exterior {s : ℝ} (hs : resolvedCutoffSquare≤s) :
    actualPillowWeightCorrection s=0 := by
  have h3 : (concreteWeldRadius 3)^2≤s := actual_cutoff_strictly_in_weld_annulus.1.le.trans hs
  rw [actualPillowWeightCorrection,(actual_pillow_cap_weight_and_label_match_flat s h3).1,sub_self]

theorem actual_pillow_torus_weight_on_old_cap (v : Bool×Bool) (z : UnitAddTorus (Fin 2))
    (hz : z∈pillowOldCapPreimage v) :
    actualPillowTorusQuietWeight z=
      actualPillowCapWeightSq (actual_corner_dist_sq 8 8 v.1 v.2 (pillowFlatTorusCover z)) := by
  unfold actualPillowTorusQuietWeight
  rw [Finset.sum_eq_single v]
  · rw [actual_pillow_profile_reads_old_distance,actualPillowWeightCorrection]
    ring
  · intro w _ hw
    rw [actual_pillow_profile_reads_old_distance]
    exact correction_zero_at_old_exterior (lt_of_not_ge (fun h=>
      Set.disjoint_left.mp (actual_pillow_old_disks_disjoint hw) h hz)).le
  · simp

theorem actual_pillow_torus_weight_on_old_exterior (z : UnitAddTorus (Fin 2))
    (hz : z∈pillowOldExteriorPreimage) :
    actualPillowTorusQuietWeight z=1 := by
  have he : pillowFlatTorusCover z∈quietExterior := hz
  unfold actualPillowTorusQuietWeight
  have ht (v : Bool×Bool) : pillowProfileTorus actualPillowWeightCorrection v z=0 := by
    rw [actual_pillow_profile_reads_old_distance]
    exact correction_zero_at_old_exterior (show resolvedCutoffSquare<
      actual_corner_dist_sq 8 8 v.1 v.2 (pillowFlatTorusCover z)
      from mem_iInter.mp he v).le
  simp [ht]

theorem actual_pillow_torus_weight_nonnegative (z : UnitAddTorus (Fin 2)) :
    0≤actualPillowTorusQuietWeight z := by
  rcases actual_pillow_old_disk_or_exterior z with ⟨v,hv⟩|hE
  · rw [actual_pillow_torus_weight_on_old_cap v z hv]
    exact actual_pillow_cap_weight_nonnegative _ (by
      obtain ⟨x,rfl⟩ := wrap_surjective z
      rw [←actual_pillow_flat_old_corner_dist_from_plane]
      unfold pillowCornerDistSq pillowSpatialDistSq
      exact add_nonneg (sq_nonneg _) (sq_nonneg _))
  · rw [actual_pillow_torus_weight_on_old_exterior z hE]
    norm_num

theorem actual_pillow_torus_weight_continuous : Continuous actualPillowTorusQuietWeight := by
  unfold actualPillowTorusQuietWeight
  have hc : Continuous actualPillowWeightCorrection :=
    actual_pillow_cap_weight_smooth.continuous.sub continuous_const
  exact continuous_const.add (continuous_finsetSum Finset.univ (fun v _=>
    pillow_profile_torus_continuous actualPillowWeightCorrection hc v))

def actualPillowWeightedHaar : Measure (UnitAddTorus (Fin 2)) :=
  (volume : Measure (UnitAddTorus (Fin 2))).withDensity (fun z=>ENNReal.ofReal (actualPillowTorusQuietWeight z))

theorem actual_pillow_physical_cover_measurable : Measurable actualPillowPhysicalCover :=
  actual_pillow_physical_cover_quotient.continuous.measurable

#print axioms actual_pillow_old_disk_or_exterior
#print axioms actual_pillow_old_disks_disjoint
#print axioms actual_pillow_profile_reads_old_distance
#print axioms actual_pillow_torus_weight_on_old_cap
#print axioms actual_pillow_torus_weight_on_old_exterior
#print axioms actual_pillow_torus_weight_nonnegative
#print axioms actual_pillow_torus_weight_continuous
end SAQG.Full.Gravity.ProductScreen
