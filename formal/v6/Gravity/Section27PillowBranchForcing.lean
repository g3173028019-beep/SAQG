import Gravity.Section27PillowRegularDescent

/-! Actual annular forcing on the entire registered branch disk. The
measured density/weight is the physical cap density of the same global
cover, not merely a radial average or an apex expansion. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Complex Function Set
noncomputable section
set_option maxHeartbeats 1300000
local instance pillowDiskMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen

private theorem axialHalf (u : ℝ) (U : |u|≤1/2) :
    pillowAxialDistance (u+1/2)=16-32*|u| := by
  have D := pillow_axial_distance_near_origin u U
  unfold pillowAxialDistance at D ⊢
  have E : (16:ℝ)/Real.pi*Real.pi=16 := div_mul_cancel₀ _ Real.pi_ne_zero
  unfold pillowFold at D ⊢
  rw [show 2*Real.pi*(u+1/2)=2*Real.pi*u+Real.pi by ring,
    Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_add_pi,Real.arccos_neg]
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re] at D
  linarith

private theorem axialShiftOther (a b : Bool) (R : a≠b) (u : ℝ) (U : |u|≤1/2) :
    pillowAxialDistance (pillowCornerCentreCoord a+u-pillowCornerCentreCoord b)=16-32*|u| := by
  cases a <;> cases b
  · exact False.elim (R rfl)
  · simp only [pillowCornerCentreCoord,Bool.false_eq_true,ite_false,ite_true,zero_add]
    have E : pillowAxialDistance (u-1/2+1)=pillowAxialDistance (u-1/2) :=
      pillow_axial_distance_periodic (u-1/2)
    rw [show u-1/2+1=u+1/2 by ring] at E
    rw [←E,axialHalf u U]
  · simp only [pillowCornerCentreCoord,Bool.false_eq_true,ite_true,ite_false,sub_zero]
    rw [add_comm,axialHalf u U]
  · exact False.elim (R rfl)

private theorem cutoffBound : resolvedCutoffSquare≤(7:ℝ)^2 := by
  have P := concreteWeldRadius_increasing.monotone (show (0:ℝ)≤4 by norm_num)
  rw [concreteWeldRadius_interior 0 (by norm_num)] at P
  exact pow_le_pow_left₀ P concreteWeldRadius_outer_bound 2

private theorem pairSmall (z : ℂ) (H : normSq z≤resolvedCutoffSquare) :
    |z.re|≤7 ∧ |z.im|≤7 := by
  have Q : z.re^2+z.im^2≤(7:ℝ)^2 := by
    simpa [normSq_apply,pow_two] using H.trans cutoffBound
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).1
    rw [sq_abs]
    linarith [sq_nonneg z.im]
  · apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).1
    rw [sq_abs]
    linarith [sq_nonneg z.re]

private def xyz (w : Bool×Bool) (z : ℂ) : ℝ×ℝ :=
  ((pillowOrientedPlane w z) 0,(pillowOrientedPlane w z) 1)

private theorem absParity (w : Bool×Bool) (y : ℝ) :
    |pillowCornerParity w*y|=|y| := by
  rw [abs_mul,show |pillowCornerParity w|=1 by
    unfold pillowCornerParity; rw [abs_mul,sheet_sign_abs,sheet_sign_abs,one_mul],one_mul]

private theorem scaledAbs (x : ℝ) : |x/32|=|x|/32 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<32)]

private theorem capSelfDist (w : Bool×Bool) (z : ℂ) (H : normSq z≤resolvedCutoffSquare) :
    pillowCornerDistSq w (xyz w z)=normSq z := by
  have ⟨A,B⟩ := pairSmall z H
  have Q : |z.re/32|≤1/2 := by rw [scaledAbs]; linarith
  have R : |(pillowCornerParity w*z.im)/32|≤1/2 := by rw [scaledAbs,absParity]; linarith
  unfold pillowCornerDistSq pillowSpatialDistSq pillowTranslate
  change (pillowAxialDistance (pillowCornerCentreCoord w.1+z.re/32-
    pillowCornerCentreCoord w.1))^2+
    (pillowAxialDistance (pillowCornerCentreCoord w.2+pillowCornerParity w*z.im/32-
    pillowCornerCentreCoord w.2))^2=_
  rw [add_sub_cancel_left,add_sub_cancel_left,pillow_axial_distance_near_origin _ Q,
    pillow_axial_distance_near_origin _ R,scaledAbs,scaledAbs,absParity]
  rw [mul_div_cancel₀ _ (by norm_num : (32:ℝ)≠0),mul_div_cancel₀ _ (by norm_num : (32:ℝ)≠0)]
  simp [normSq_apply,pow_two]

private theorem capOtherDist (w j : Bool×Bool) (E : j≠w) (z : ℂ)
    (H : normSq z≤resolvedCutoffSquare) : 36≤pillowCornerDistSq j (xyz w z) := by
  have ⟨A,B⟩ := pairSmall z H
  have Q : |z.re/32|≤1/2 := by rw [scaledAbs]; linarith
  have R : |(pillowCornerParity w*z.im)/32|≤1/2 := by rw [scaledAbs,absParity]; linarith
  have D : w.1≠j.1 ∨ w.2≠j.2 := by
    by_contra! C
    exact E (Prod.ext C.1.symm C.2.symm)
  unfold pillowCornerDistSq pillowSpatialDistSq pillowTranslate
  change 36≤(pillowAxialDistance (pillowCornerCentreCoord w.1+z.re/32-
    pillowCornerCentreCoord j.1))^2+
    (pillowAxialDistance (pillowCornerCentreCoord w.2+pillowCornerParity w*z.im/32-
    pillowCornerCentreCoord j.2))^2
  rcases D with C|C
  · rw [axialShiftOther _ _ C _ Q,scaledAbs]
    have D : (9:ℝ)≤16-32*(|z.re|/32) := by linarith
    have E := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9) D 2
    linarith [sq_nonneg (pillowAxialDistance (pillowCornerCentreCoord w.2+
      pillowCornerParity w*z.im/32-pillowCornerCentreCoord j.2))]
  · rw [axialShiftOther _ _ C _ R,scaledAbs,absParity]
    have D : (9:ℝ)≤16-32*(|z.im|/32) := by linarith
    have E := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9) D 2
    linarith [sq_nonneg (pillowAxialDistance (pillowCornerCentreCoord w.1+
      z.re/32-pillowCornerCentreCoord j.1))]

theorem actual_annular_forcing_exact_on_registered_branch (F : ℝ) (v w : Bool×Bool)
    (t : ℝ) (z : ℂ) (Z : normSq z≤resolvedCutoffSquare) :
    originalAnnularFourierSource F v t (pillowOrientedPlane w z)=
      -((concreteAnnularPulse F v t (actualRegisteredPillowCapPoint w (branchPair z))-
        quietMean actualFourCoreQuietArea (concreteAnnularPulse F v t))/F) *
      actualPillowCapWeightSq (normSq z) := by
  let q := xyz w z
  have Self : pillowCornerDistSq w q=normSq z := capSelfDist w z Z
  have Other (j : Bool×Bool) (E : j≠w) : 36≤pillowCornerDistSq j q := capOtherDist w j E z Z
  have G : actualPillowGlobalWeight q=actualPillowCapWeightSq (normSq z) := by
    unfold actualPillowGlobalWeight
    rw [Finset.sum_eq_single w]
    · rw [actualPillowWeightCorrection,Self]
      ring
    · intro j _ E
      exact actual_pillow_weight_correction_vanishes _ (Other j E)
    · simp
  have R : actualPillowGlobalAnnularShape v q=
      actualPillowCapWeightSq (normSq z) *
        concreteAnnularCoreReadout v (actualRegisteredPillowCapPoint w (branchPair z)) := by
    by_cases E : v=w
    · subst v
      have ZD : branchPair z∈ActualPillowCapDisk := by
        change cornerNormSq (branchPair z) ≤ isothermalRadius 4/isoWeldScale
        rw [actual_cap_isothermal_radius_weld_collar 4 (by norm_num),mul_div_cancel_left₀ _ isoWeldScale_pos.ne']
        simpa [cornerNormSq,branchPair,normSq_apply,pow_two,resolvedCutoffSquare] using Z
      have C := actual_pillow_cap_branch_native_on_disc (branchPair z) ZD
      let r : CornerDisc 4 := ⟨actualNativePillowCapPoint (branchPair z),C⟩
      have T : clampCap (actualNativePillowCapPoint (branchPair z))=r :=
        Subtype.ext (actual_clamp_cap_is_exact _ C)
      change actualPillowAnnularWeighted (pillowCornerDistSq w q)=_
      unfold actualRegisteredPillowCapPoint capCartesianToScreen concreteAnnularCoreReadout
      rw [T,actual_cap_chart_old_distance]
      change actualPillowAnnularWeighted (pillowCornerDistSq w q)=
        actualPillowCapWeightSq (normSq z) *
          annularCutoff ((concreteWeldRadius (cornerRad (actualNativePillowCapPoint (branchPair z))))^2)
      rw [Self,actualPillowAnnularWeighted,actualPillowOldDistSq,actual_native_pillow_cap_radius]
      congr 3
      simp [cornerNormSq,branchPair,normSq_apply,pow_two]
    · have N : actualRegisteredPillowCapPoint w (branchPair z)∉actualQuietCapPatch v := by
        intro T
        exact Set.disjoint_left.mp (actual_quiet_cap_patch_disjoint v w E) T
          (actual_cartesian_cap_lands_in_its_patch w _)
      unfold actualPillowGlobalAnnularShape
      rw [actual_pillow_annular_weighted_vanishes _ (Other v E),
        actual_annular_core_readout_dark_outside v _ N,mul_zero]
  change actualPillowLiftedAnnularRHS F v t q=_
  unfold actualPillowLiftedAnnularRHS concreteAnnularPulse
  rw [G,R]
  ring

#print axioms actual_annular_forcing_exact_on_registered_branch
end
end SAQG.Full.Gravity.ProductScreen

