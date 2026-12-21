import Gravity.Section27PillowArbitraryContinuity
import Gravity.Section27PillowWeldPDE

/-! Actual source identification for arbitrary measured P. All
coefficients are the exact quiet metric's cap or weld weight; nothing
on the torus is renormalized to fit a selected profile. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Function Complex Laplacian MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1300000
local instance pillowGeneralFieldsMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen

theorem actual_pillow_weight_on_native_cap (w : Bool×Bool) (z : ℂ)
    (B : normSq z≤resolvedCutoffSquare) :
    actualPillowWeightPlane (pillowOrientedPlane w z)=actualPillowCapWeightSq (normSq z) := by
  let x := pillowOrientedPlane w z
  let q := (x 0,x 1)
  have T : pillowCornerDistSq w q=normSq z :=
    (actual_pillow_flat_old_corner_dist_from_plane w x).trans
      (actual_pillow_native_old_own_distance w z B)
  have O (j : Bool×Bool) (N : j≠w) :
      (concreteWeldRadius 3)^2≤pillowCornerDistSq j q := by
    change (concreteWeldRadius 3)^2≤pillowCornerDistSq j (x 0,x 1)
    rw [actual_pillow_flat_old_corner_dist_from_plane]
    exact actual_cutoff_strictly_in_weld_annulus.1.le.trans
      (actual_pillow_native_old_other_distance w j N z B).le
  change actualPillowGlobalWeight q=_
  unfold actualPillowGlobalWeight
  rw [Finset.sum_eq_single w]
  · rw [actualPillowWeightCorrection,T]
    ring
  · intro j _ N
    unfold actualPillowWeightCorrection
    rw [(actual_pillow_cap_weight_and_label_match_flat _ (O j N)).1,sub_self]
  · simp

theorem actual_pillow_weight_on_flat_collar (x : Plane)
    (E : pillowFlatTorusCover (wrap x)∈pillowOuterCollar) :
    actualPillowWeightPlane x=1 := by
  unfold actualPillowWeightPlane actualPillowGlobalWeight
  have R : (∑ w : Bool×Bool, actualPillowWeightCorrection (pillowCornerDistSq w (x 0,x 1)))=0 := by
    refine Finset.sum_eq_zero fun w _=>?_
    have T : (concreteWeldRadius 3)^2≤pillowCornerDistSq w (x 0,x 1) := by
      rw [actual_pillow_flat_old_corner_dist_from_plane]
      exact (E w).le
    unfold actualPillowWeightCorrection
    rw [(actual_pillow_cap_weight_and_label_match_flat _ T).1,sub_self]
  rw [R,add_zero]

def actualGeneralPillowIsoSource (F : ℝ) (P : ℝ×FourCoreScreen→ℝ)
    (w : Bool×Bool) (a : ℝ × ℂ) : ℝ :=
  -((P (a.1,capCartesianToScreen w (actualPillowIsoPoint w a.2)) -
    quietMean actualFourCoreQuietArea (fun p=>P (a.1,p)))/F) *
    (isoWeldScale^2*(capConformalWeight (cornerRad (actualPillowIsoPoint w a.2)))^2)

theorem actual_general_rhs_native_cap_exact (F : ℝ) (P : ℝ×FourCoreScreen→ℝ)
    (w : Bool×Bool) (t : ℝ) (z : ℂ) (B : normSq z≤resolvedCutoffSquare) :
    actualGeneralPillowRHS F P (t,pillowOrientedPlane w z)=
      pillowLiftDensity (fun y=>actualGeneralPillowIsoSource F P w (t,y)) z := by
  unfold actualGeneralPillowRHS physicalPeriodicReadout pillowLiftDensity actualGeneralPillowIsoSource
  dsimp only
  rw [actual_pillow_weight_on_native_cap w z B,actual_pillow_native_branch_map w z B,
    actual_pillow_iso_point_square_any]
  unfold actualRegisteredPillowCapPoint actualPillowCapWeightSq
  rw [actual_native_pillow_cap_radius,
    show cornerNormSq (branchPair z)=normSq z by simp [cornerNormSq,branchPair,normSq_apply,pow_two]]
  ring

theorem actual_general_rhs_flat_collar_exact (F : ℝ) (P : ℝ×FourCoreScreen→ℝ)
    (t : ℝ) (x : Plane) (E : pillowFlatTorusCover (wrap x)∈pillowOuterCollar) :
    actualGeneralPillowRHS F P (t,x)=
      -(P (t,pillowFlatTorusCover (wrap x))-
        quietMean actualFourCoreQuietArea (fun p=>P (t,p)))/F := by
  unfold actualGeneralPillowRHS physicalPeriodicReadout
  dsimp only
  rw [actual_pillow_collar_unchanged_physical x E,actual_pillow_weight_on_flat_collar x E,mul_one]
  rw [neg_div]

private theorem doublePlaneCentreIntegral (w : Bool×Bool) :
    ∃ k : Wave, lattice k=(2:ℝ) • pillowPlaneCentre w := by
  refine ⟨![if w.1 then 1 else 0,if w.2 then 1 else 0],?_⟩
  funext j
  rcases w with ⟨a,b⟩
  cases a <;> cases b <;> fin_cases j <;> norm_num [lattice,pillowPlaneCentre,pillowCornerCentreCoord]

theorem actual_oriented_cap_periodic_even (U : Plane→ℝ) (P : LatticePeriodic U)
    (E : Function.Even U) (w : Bool×Bool) :
    Function.Even (U ∘ pillowOrientedPlane w) := by
  obtain ⟨k,K⟩ := doublePlaneCentreIntegral w
  intro z
  have H : pillowOrientedPlane w (-z)= -pillowOrientedPlane w z+lattice k := by
    rw [pillow_oriented_plane_affine w (-z),pillow_oriented_plane_affine w z,K]
    unfold pillowFrame
    rw [map_neg,map_neg,smul_neg]
    module
  change U (pillowOrientedPlane w (-z))=U (pillowOrientedPlane w z)
  rw [H,P,E]

#print axioms actual_pillow_weight_on_native_cap
#print axioms actual_pillow_weight_on_flat_collar
#print axioms actual_general_rhs_native_cap_exact
#print axioms actual_general_rhs_flat_collar_exact
#print axioms actual_oriented_cap_periodic_even
end
end SAQG.Full.Gravity.ProductScreen

