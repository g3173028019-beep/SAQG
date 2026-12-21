import Gravity.Section27PillowCover
import Gravity.Section27PillowRadialLift

/-! A genuine smooth periodic lift of the original measured annular
pulse and quiet-area weight on the normalized flat torus. The capped
radial profiles match the constant output before the cut locus. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set Filter MeasureTheory Complex
open scoped Topology
noncomputable section
set_option maxHeartbeats 1250000

local instance pillowRHSMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen

def pillowAxialDistance (x : ℝ) : ℝ := 8+pillowFold (Circle.exp (2*Real.pi*x))

theorem pillow_axial_distance_continuous : Continuous pillowAxialDistance :=
  continuous_const.add (pillow_fold_continuous.comp (Circle.exp.continuous.comp (by fun_prop)))

theorem pillow_axial_distance_periodic : Function.Periodic pillowAxialDistance 1 := by
  intro t
  unfold pillowAxialDistance
  rw [show 2*Real.pi*(t+1)=2*Real.pi*t+2*Real.pi by ring,Circle.periodic_exp]

theorem pillow_axial_distance_even (t : ℝ) : pillowAxialDistance (-t)=pillowAxialDistance t := by
  unfold pillowAxialDistance
  rw [show 2*Real.pi*(-t)= -(2*Real.pi*t) by ring,Circle.exp_neg,pillow_fold_inversion]

theorem pillow_axial_distance_near_origin (t : ℝ) (H : |t|≤1/2) :
    pillowAxialDistance t=32*|t| := by
  have ht : |t|∈Icc (0:ℝ) (1/2) := ⟨abs_nonneg _,H⟩
  have E : pillowAxialDistance t=pillowAxialDistance |t| := by
    rcases le_total 0 t with U|U
    · rw [abs_of_nonneg U]
    · rw [abs_of_nonpos U,pillow_axial_distance_even]
  rw [E,pillowAxialDistance,pillow_fold_on_front_arc _ ht]
  ring

theorem pillow_axial_distance_integer_translate (t : ℝ) (n : ℤ)
    (H : |t-(n:ℝ)|≤1/2) : pillowAxialDistance t=32*|t-(n:ℝ)| := by
  have Q : Function.Periodic pillowAxialDistance ((n:ℝ)*1) := pillow_axial_distance_periodic.int_mul n
  have E : pillowAxialDistance ((t-(n:ℝ))+(n:ℝ))=pillowAxialDistance (t-(n:ℝ)) := by
    simpa only [mul_one] using Q (t-(n:ℝ))
  rw [sub_add_cancel] at E
  exact E.trans (pillow_axial_distance_near_origin _ H)

def pillowSpatialDistSq (z : ℝ×ℝ) : ℝ :=
  (pillowAxialDistance z.1)^2+(pillowAxialDistance z.2)^2

theorem pillow_spatial_dist_sq_continuous : Continuous pillowSpatialDistSq :=
  ((pillow_axial_distance_continuous.comp continuous_fst).pow 2).add
    ((pillow_axial_distance_continuous.comp continuous_snd).pow 2)

def pillowCornerCentreCoord (s : Bool) : ℝ := if s then 1/2 else 0

def pillowTranslate (v : Bool×Bool) (z : ℝ×ℝ) : ℝ×ℝ :=
  (z.1-pillowCornerCentreCoord v.1,z.2-pillowCornerCentreCoord v.2)

def pillowCornerDistSq (v : Bool×Bool) (z : ℝ×ℝ) : ℝ :=
  pillowSpatialDistSq (pillowTranslate v z)

theorem pillow_corner_dist_periodic_x (v : Bool×Bool) (x y : ℝ) :
    pillowCornerDistSq v (x+1,y)=pillowCornerDistSq v (x,y) := by
  unfold pillowCornerDistSq pillowSpatialDistSq pillowTranslate
  change (pillowAxialDistance (x+1-pillowCornerCentreCoord v.1))^2+_ =
    (pillowAxialDistance (x-pillowCornerCentreCoord v.1))^2+_
  rw [show x+1-pillowCornerCentreCoord v.1=(x-pillowCornerCentreCoord v.1)+1 by ring,
    pillow_axial_distance_periodic]

theorem pillow_corner_dist_periodic_y (v : Bool×Bool) (x y : ℝ) :
    pillowCornerDistSq v (x,y+1)=pillowCornerDistSq v (x,y) := by
  unfold pillowCornerDistSq pillowSpatialDistSq pillowTranslate
  change _+(pillowAxialDistance (y+1-pillowCornerCentreCoord v.2))^2 =
    _+(pillowAxialDistance (y-pillowCornerCentreCoord v.2))^2
  rw [show y+1-pillowCornerCentreCoord v.2=(y-pillowCornerCentreCoord v.2)+1 by ring,
    pillow_axial_distance_periodic]

private theorem pillow_axial_distance_even_at_half_shift (s : Bool) (t : ℝ) :
    pillowAxialDistance (-t-pillowCornerCentreCoord s)=
      pillowAxialDistance (t-pillowCornerCentreCoord s) := by
  cases s
  · simp only [pillowCornerCentreCoord,Bool.false_eq_true,ite_false,sub_zero]
    exact pillow_axial_distance_even t
  · simp only [pillowCornerCentreCoord,ite_true]
    rw [show -t-1/2= -(t-1/2+1) by ring,pillow_axial_distance_even,pillow_axial_distance_periodic]

theorem pillow_corner_dist_even (v : Bool×Bool) (z : ℝ×ℝ) :
    pillowCornerDistSq v (-z)=pillowCornerDistSq v z := by
  unfold pillowCornerDistSq pillowSpatialDistSq pillowTranslate
  simp only [Prod.fst_neg,Prod.snd_neg,pillow_axial_distance_even_at_half_shift]

/-- Compact radial profiles with support inside the half-width
cut locus are globally smooth after periodic continuation. -/
theorem pillow_compact_radial_profile_smooth (f : ℝ→ℝ)
    (F : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (Z : ∀ s≥36, f s=0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ∘ pillowSpatialDistSq) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let k₁ := ⌊p.1+1/2⌋
  let k₂ := ⌊p.2+1/2⌋
  have P₁ : |p.1-(k₁:ℝ)|≤1/2 := by
    have A : (k₁:ℝ)≤p.1+1/2 := Int.floor_le _
    have B : p.1+1/2<(k₁:ℝ)+1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have P₂ : |p.2-(k₂:ℝ)|≤1/2 := by
    have A : (k₂:ℝ)≤p.2+1/2 := Int.floor_le _
    have B : p.2+1/2<(k₂:ℝ)+1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  by_cases H₁ : |p.1-(k₁:ℝ)|<1/2
  · by_cases H₂ : |p.2-(k₂:ℝ)|<1/2
    · let q := fun z : ℝ×ℝ => (32*(z.1-(k₁:ℝ)))^2+(32*(z.2-(k₂:ℝ)))^2
      have C₁ : Continuous fun z : ℝ×ℝ => |z.1-(k₁:ℝ)| := by fun_prop
      have C₂ : Continuous fun z : ℝ×ℝ => |z.2-(k₂:ℝ)| := by fun_prop
      have Q : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q := by unfold q; fun_prop
      apply ((F.comp Q).contDiffAt (x:=p)).congr_of_eventuallyEq
      filter_upwards [C₁.continuousAt (Iio_mem_nhds H₁),C₂.continuousAt (Iio_mem_nhds H₂)] with z T₁ T₂
      change f (pillowSpatialDistSq z)=f (q z)
      congr 1
      unfold pillowSpatialDistSq q
      rw [pillow_axial_distance_integer_translate z.1 k₁ T₁.le,
        pillow_axial_distance_integer_translate z.2 k₂ T₂.le]
      simp only [mul_pow,sq_abs]
    · have E : |p.2-(k₂:ℝ)|=1/2 := le_antisymm P₂ (not_lt.mp H₂)
      have C : 36<pillowSpatialDistSq p := by
        unfold pillowSpatialDistSq
        rw [pillow_axial_distance_integer_translate p.2 k₂ P₂,E]
        nlinarith [sq_nonneg (pillowAxialDistance p.1)]
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [pillow_spatial_dist_sq_continuous.continuousAt (Ioi_mem_nhds C)] with z J
      exact Z _ (show 36<pillowSpatialDistSq z from J).le
  · have E : |p.1-(k₁:ℝ)|=1/2 := le_antisymm P₁ (not_lt.mp H₁)
    have C : 36<pillowSpatialDistSq p := by
      unfold pillowSpatialDistSq
      rw [pillow_axial_distance_integer_translate p.1 k₁ P₁,E]
      nlinarith [sq_nonneg (pillowAxialDistance p.2)]
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [pillow_spatial_dist_sq_continuous.continuousAt (Ioi_mem_nhds C)] with z J
    exact Z _ (show 36<pillowSpatialDistSq z from J).le

private theorem actual_collar_sq_le_cutoff : (concreteWeldRadius 3)^2≤36 := by
  rw [concreteWeldRadius_collar 3 (by norm_num)]
  have A : 0≤3+concreteWeldIntercept := by linarith [concreteWeldIntercept_bounds.1]
  have B : 3+concreteWeldIntercept≤6 := by linarith [concreteWeldIntercept_bounds.2]
  exact (pow_le_pow_left₀ A B 2).trans_eq (by norm_num)

def actualPillowWeightCorrection (s : ℝ) : ℝ := actualPillowCapWeightSq s-1

def actualPillowAnnularWeighted (s : ℝ) : ℝ :=
  actualPillowCapWeightSq s*annularCutoff (actualPillowOldDistSq s)

theorem actual_pillow_weight_correction_vanishes (s : ℝ) (S : 36≤s) :
    actualPillowWeightCorrection s=0 := by
  unfold actualPillowWeightCorrection
  rw [(actual_pillow_cap_weight_and_label_match_flat s (actual_collar_sq_le_cutoff.trans S)).1,sub_self]

theorem actual_pillow_annular_weighted_vanishes (s : ℝ) (S : 36≤s) :
    actualPillowAnnularWeighted s=0 := by
  unfold actualPillowAnnularWeighted
  rw [(actual_pillow_cap_weight_and_label_match_flat s (actual_collar_sq_le_cutoff.trans S)).2,
    actual_annular_cutoff_zero_inner_or_outer (Or.inr ((by norm_num : (1:ℝ)≤36).trans S)),mul_zero]

private theorem pillowProfile_on_corner_smooth (f : ℝ→ℝ)
    (F : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (Z : ∀ s≥36, f s=0) (v : Bool×Bool) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z=>f (pillowCornerDistSq v z)) := by
  have C : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pillowTranslate v) := by
    unfold pillowTranslate
    fun_prop
  exact (pillow_compact_radial_profile_smooth f F Z).comp C

def actualPillowGlobalWeight (z : ℝ×ℝ) : ℝ :=
  1+∑ v : Bool×Bool, actualPillowWeightCorrection (pillowCornerDistSq v z)

def actualPillowGlobalAnnularShape (v : Bool×Bool) (z : ℝ×ℝ) : ℝ :=
  actualPillowAnnularWeighted (pillowCornerDistSq v z)

theorem actual_pillow_global_weight_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) actualPillowGlobalWeight := by
  unfold actualPillowGlobalWeight
  apply contDiff_const.add
  apply ContDiff.sum
  intro v _
  exact pillowProfile_on_corner_smooth actualPillowWeightCorrection
    (actual_pillow_cap_weight_smooth.sub contDiff_const) actual_pillow_weight_correction_vanishes v

theorem actual_pillow_global_shape_smooth (v : Bool×Bool) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (actualPillowGlobalAnnularShape v) :=
  pillowProfile_on_corner_smooth actualPillowAnnularWeighted
    (actual_pillow_cap_weight_smooth.mul (actual_annular_cutoff_contDiff.comp actual_pillow_old_dist_smooth))
    actual_pillow_annular_weighted_vanishes v

def actualPillowLiftedAnnularRHS (F : ℝ) (v : Bool×Bool) (u : ℝ) (z : ℝ×ℝ) : ℝ :=
  -((uniformPulseReadout F ⟨u,0,0,0⟩ /
      quietMean actualFourCoreQuietArea (concreteAnnularCoreReadout v)) *
        actualPillowGlobalAnnularShape v z -
    quietMean actualFourCoreQuietArea (concreteAnnularPulse F v u)*actualPillowGlobalWeight z)/F

theorem actual_pillow_lifted_annular_rhs_smooth (F : ℝ) (v : Bool×Bool) (u : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (actualPillowLiftedAnnularRHS F v u) :=
  (((contDiff_const.mul (actual_pillow_global_shape_smooth v)).sub
    (contDiff_const.mul actual_pillow_global_weight_smooth)).neg).div_const F

theorem actual_pillow_lifted_annular_rhs_periodic_x (F : ℝ) (v : Bool×Bool) (u y : ℝ) :
    Function.Periodic (fun x=>actualPillowLiftedAnnularRHS F v u (x,y)) 1 := by
  intro x
  unfold actualPillowLiftedAnnularRHS actualPillowGlobalWeight actualPillowGlobalAnnularShape
  simp_rw [pillow_corner_dist_periodic_x]

theorem actual_pillow_lifted_annular_rhs_periodic_y (F : ℝ) (v : Bool×Bool) (u x : ℝ) :
    Function.Periodic (fun y=>actualPillowLiftedAnnularRHS F v u (x,y)) 1 := by
  intro y
  unfold actualPillowLiftedAnnularRHS actualPillowGlobalWeight actualPillowGlobalAnnularShape
  simp_rw [pillow_corner_dist_periodic_y]

theorem actual_pillow_lifted_annular_rhs_even (F : ℝ) (v : Bool×Bool) (u : ℝ) (z : ℝ×ℝ) :
    actualPillowLiftedAnnularRHS F v u (-z)=actualPillowLiftedAnnularRHS F v u z := by
  unfold actualPillowLiftedAnnularRHS actualPillowGlobalWeight actualPillowGlobalAnnularShape
  simp_rw [pillow_corner_dist_even]

#print axioms pillow_compact_radial_profile_smooth
#print axioms actual_pillow_weight_correction_vanishes
#print axioms actual_pillow_annular_weighted_vanishes
#print axioms actual_pillow_global_weight_smooth
#print axioms actual_pillow_global_shape_smooth
#print axioms actual_pillow_lifted_annular_rhs_smooth
#print axioms actual_pillow_lifted_annular_rhs_periodic_x
#print axioms actual_pillow_lifted_annular_rhs_periodic_y
#print axioms actual_pillow_lifted_annular_rhs_even
end
end SAQG.Full.Gravity.ProductScreen
