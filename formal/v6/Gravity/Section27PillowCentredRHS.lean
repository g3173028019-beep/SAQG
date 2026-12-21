import Gravity.Section27PillowFlatFrame
import Gravity.Section27PillowEvenSolve

/-! Exact near-centre readback for all four actual registered corners.
The frame uses a genuine real coordinate rescaling, fixed by the
positive collar factor, rather than a freely fitted density. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Complex Function Laplacian
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1100000
local instance pillowCentreMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen

def pillowPlaneCentre (w : Bool×Bool) : Plane :=
  ![pillowCornerCentreCoord w.1,pillowCornerCentreCoord w.2]

def pillowBranchScale : ℝ := 32*Real.sqrt isoWeldScale

theorem pillow_branch_scale_pos : 0<pillowBranchScale :=
  mul_pos (by norm_num) (Real.sqrt_pos.2 isoWeldScale_pos)

private theorem scaleSquare : pillowBranchScale^2=(32:ℝ)^2*isoWeldScale := by
  unfold pillowBranchScale
  rw [mul_pow,Real.sq_sqrt isoWeldScale_pos.le]

def pillowBranchFrame (w : Bool×Bool) : ℂ→Plane :=
  pillowFrame (pillowPlaneCentre w) pillowBranchScale

private def coords (x : Plane) : ℝ×ℝ := (x 0,x 1)

private theorem frame_smooth (w : Bool×Bool) :
    ContDiff ℝ ∞ (pillowBranchFrame w) := by
  unfold pillowBranchFrame pillowFrame
  exact contDiff_const.add (pillowComplexToPlane.contDiff.const_smul _)

private theorem selfCoord (w : Bool×Bool) (z : ℂ) :
    pillowTranslate w (coords (pillowBranchFrame w z))=
      (pillowBranchScale⁻¹*z.re,pillowBranchScale⁻¹*z.im) := by
  apply Prod.ext <;>
    simp [pillowTranslate,coords,pillowBranchFrame,pillowFrame,pillowPlaneCentre,
      pillowComplexToPlane]

private theorem squareRead (z : ℂ) (A : |pillowBranchScale⁻¹*z.re|≤1/2)
    (B : |pillowBranchScale⁻¹*z.im|≤1/2) (w : Bool×Bool) :
    pillowCornerDistSq w (coords (pillowBranchFrame w z))=normSq z/isoWeldScale := by
  unfold pillowCornerDistSq
  rw [selfCoord]
  unfold pillowSpatialDistSq
  rw [pillow_axial_distance_near_origin _ A,pillow_axial_distance_near_origin _ B,
    mul_pow,mul_pow,sq_abs,sq_abs,mul_pow,mul_pow,inv_pow,scaleSquare,normSq_apply]
  field_simp [isoWeldScale_pos.ne']

private theorem squareRead_near (w : Bool×Bool) :
    ∀ᶠ z in 𝓝 (0:ℂ), pillowCornerDistSq w (coords (pillowBranchFrame w z))=
      normSq z/isoWeldScale := by
  have C₁ : Continuous fun z : ℂ=>|pillowBranchScale⁻¹*z.re| := by fun_prop
  have C₂ : Continuous fun z : ℂ=>|pillowBranchScale⁻¹*z.im| := by fun_prop
  have E₁ : |pillowBranchScale⁻¹*(0:ℂ).re|<(1/2:ℝ) := by simp
  have E₂ : |pillowBranchScale⁻¹*(0:ℂ).im|<(1/2:ℝ) := by simp
  filter_upwards [C₁.continuousAt (Iio_mem_nhds E₁),C₂.continuousAt (Iio_mem_nhds E₂)]
    with z A B
  exact squareRead z (show |pillowBranchScale⁻¹*z.re|<1/2 from A).le
    (show |pillowBranchScale⁻¹*z.im|<1/2 from B).le w

private theorem centre_zero (w : Bool×Bool) :
    coords (pillowBranchFrame w 0)=(pillowCornerCentreCoord w.1,pillowCornerCentreCoord w.2) := by
  simp [pillowBranchFrame,pillowFrame,coords,pillowPlaneCentre]

private theorem otherDistance (w j : Bool×Bool) (H : j≠w) :
    36 < pillowCornerDistSq j (coords (pillowBranchFrame w 0)) := by
  rw [centre_zero]
  rcases w with ⟨w₁,w₂⟩
  rcases j with ⟨j₁,j₂⟩
  have Z := pillow_axial_distance_near_origin 0 (by norm_num)
  have P := pillow_axial_distance_near_origin (1/2) (by norm_num)
  have M := pillow_axial_distance_near_origin (-1/2) (by norm_num)
  norm_num at Z P M
  cases w₁ <;> cases w₂ <;> cases j₁ <;> cases j₂ <;>
    simp_all [pillowCornerDistSq,pillowTranslate,pillowSpatialDistSq,pillowCornerCentreCoord] <;>
    norm_num [Z,P,M]

private theorem otherDistance_near (w : Bool×Bool) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ j : Bool×Bool, j≠w →
      36 ≤ pillowCornerDistSq j (coords (pillowBranchFrame w z)) := by
  apply eventually_all.mpr
  intro j
  by_cases J : j=w
  · exact Eventually.of_forall fun _ H=>False.elim (H J)
  have D : Continuous (fun z=>pillowCornerDistSq j (coords (pillowBranchFrame w z))) := by
    have C : Continuous coords := by unfold coords; fun_prop
    have E : Continuous (pillowTranslate j) := by unfold pillowTranslate; fun_prop
    exact (pillow_spatial_dist_sq_continuous.comp (E.comp C)).comp (frame_smooth w).continuous
  filter_upwards [D.continuousAt (Ioi_mem_nhds (otherDistance w j J))] with z H _
  exact (show 36<pillowCornerDistSq j (coords (pillowBranchFrame w z)) from H).le

private theorem normSqSmall :
    ∀ᶠ z in 𝓝 (0:ℂ), normSq z≤(1/4:ℝ) := by
  have C : Continuous Complex.normSq := by
    rw [show (Complex.normSq : ℂ→ℝ)=(fun z=>‖z‖^2) from funext normSq_eq_norm_sq]
    exact continuous_norm.pow 2
  have G : normSq (0:ℂ)<(1/4:ℝ) := by norm_num
  filter_upwards [C.continuousAt (Iio_mem_nhds G)] with z Z
  exact (show normSq z<(1/4:ℝ) from Z).le

private theorem weightAtSelf (z : ℂ) (H : normSq z≤(1/4:ℝ)) :
    actualPillowCapWeightSq (normSq z/isoWeldScale)=4*isoWeldScale*normSq z ∧
    actualPillowAnnularWeighted (normSq z/isoWeldScale)=0 := by
  have N : normSq z≤1 := H.trans (by norm_num)
  have R : actualPillowRadius (normSq z/isoWeldScale)=normSq z := by
    have E := actual_pillow_radius_at_iso (normSq z)
    rw [isothermalRadius_at_centre _ N] at E
    exact E
  have W : actualPillowCapWeightSq (normSq z/isoWeldScale)=4*isoWeldScale*normSq z := by
    unfold actualPillowCapWeightSq
    rw [R,actual_isothermal_cap_centre_unit_weight _ N,one_pow,mul_one]
    field_simp [isoWeldScale_pos.ne']
  refine ⟨W,?_⟩
  unfold actualPillowAnnularWeighted actualPillowOldDistSq
  rw [R,concreteWeldRadius_interior _ N,
    actual_annular_cutoff_zero_inner_or_outer (Or.inl (by nlinarith [normSq_nonneg z])),
    mul_zero]

theorem actual_annular_rhs_on_each_pillow_branch (F : ℝ) (v w : Bool×Bool) (t : ℝ) :
    ∀ᶠ z in 𝓝 (0:ℂ),
      originalAnnularFourierSource F v t (pillowBranchFrame w z)=
        isoWeldScale * (4*normSq z *
          (quietMean actualFourCoreQuietArea (concreteAnnularPulse F v t)/F)) := by
  filter_upwards [squareRead_near w,otherDistance_near w,normSqSmall] with z S O Q
  have W := weightAtSelf z Q
  let a := coords (pillowBranchFrame w z)
  have Z : actualPillowGlobalAnnularShape v a=0 := by
    unfold actualPillowGlobalAnnularShape
    by_cases E : v=w
    · subst v
      rw [show pillowCornerDistSq w a=_ from S,W.2]
    · exact actual_pillow_annular_weighted_vanishes _ (O v E)
  have A : actualPillowGlobalWeight a=4*isoWeldScale*normSq z := by
    unfold actualPillowGlobalWeight
    rw [Finset.sum_eq_single w]
    · rw [actualPillowWeightCorrection,show pillowCornerDistSq w a=_ from S,W.1]
      ring
    · intro j _ N
      exact actual_pillow_weight_correction_vanishes _ (O j N)
    · simp
  change actualPillowLiftedAnnularRHS F v t a=_
  unfold actualPillowLiftedAnnularRHS
  rw [Z,A]
  ring

#print axioms pillow_branch_scale_pos
#print axioms actual_annular_rhs_on_each_pillow_branch
end
end SAQG.Full.Gravity.ProductScreen

