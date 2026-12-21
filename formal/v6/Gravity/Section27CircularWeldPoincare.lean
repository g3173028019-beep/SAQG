import Gravity.Section27WeldPoincareMeasure
import Gravity.Section27MeasuredCapPoincare
import Mathlib.Tactic.FieldSimp

/-! Measured local rectangular Poincaré bound across the actual circular
weld, with the conformal inverse-metric/area cancellation. Re-derived
after reset. -/
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen.WeldPoincare

open LocalPoincare
local instance weldBoxMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance weldBoxBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

private theorem weld_lower_positive : 0<weldAnnulusLower := by
  unfold weldAnnulusLower
  have h := concreteWeldRadius_increasing (show (0:ℝ)<3 by norm_num)
  rw [concreteWeldRadius_interior 0 (by norm_num)] at h
  exact sq_pos_of_pos h

def oldWeldBoxBound : ℝ := (4*weldAnnulusLower)⁻¹

theorem original_old_weld_weight_bound {z : ℝ×ℝ} (hz : z∈OldWeldAnnulus) :
    0<oldWeldChartWeight z ∧ oldWeldChartWeight z≤oldWeldBoxBound := by
  have hr : 0<cornerRad z := weld_lower_positive.trans hz.1
  change 0<1/(4*cornerRad z) ∧ 1/(4*cornerRad z)≤(4*weldAnnulusLower)⁻¹
  refine ⟨by positivity,?_⟩
  rw [←one_div]
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) weld_lower_positive)
    (mul_le_mul_of_nonneg_left hz.1.le (by norm_num))

theorem original_actual_weld_cartesian_box_poincare
    {a b c d : ℝ} (hab : a<b) (hcd : c<d)
    (hbox : Icc a b×ˢ Icc c d⊆OldWeldAnnulus)
    (f X Y : (ℝ×ℝ)→ℝ) (hf : Continuous f) (hX : Continuous X) (hY : Continuous Y)
    (hDx : ∀ x∈Icc a b, ∀ y∈Icc c d, HasDerivAt (fun t=>f (t,y)) (X (x,y)) x)
    (hDy : ∀ x∈Icc a b, ∀ y∈Icc c d, HasDerivAt (fun t=>f (x,t)) (Y (x,y)) y) :
    let m := rectangleMean a b c d f
    let D := rectDomain a b c d
    (∫ z in D,(f z-m)^2 ∂ActualWeldOldArea) ≤
      oldWeldBoxBound*(2*max ((b-a)^2) ((d-c)^2))*
        ∫ z in D,4*cornerRad z*((X z)^2+(Y z)^2) ∂ActualWeldOldArea := by
  dsimp only
  let m := rectangleMean a b c d f
  let D := rectDomain a b c d
  let V : (ℝ×ℝ) → ℝ := fun z => (f z-m)^2
  let A : (ℝ×ℝ) → ℝ := fun z => (X z)^2
  let B : (ℝ×ℝ) → ℝ := fun z => (Y z)^2
  let R := Icc a b×ˢ Icc c d
  have hD : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioc
  have hIn : D⊆R := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hVR : Continuous V := (hf.sub continuous_const).pow 2
  have hAc : Continuous A := hX.pow 2
  have hBc : Continuous B := hY.pow 2
  have hRad : Continuous cornerRad := by unfold cornerRad cornerNormSq; fun_prop
  have hw : ContinuousOn oldWeldChartWeight R := by
    refine continuousOn_const.div (hRad.continuousOn.const_mul 4) ?_
    intro z hz
    have hp := weld_lower_positive.trans (hbox hz).1
    exact (mul_pos (by norm_num : (0:ℝ)<4) hp).ne'
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hInt (g : (ℝ×ℝ)→ℝ) (hg : ContinuousOn g R) : IntegrableOn g D :=
    (hg.integrableOn_compact hR).mono_set hIn
  have hV :
      (∫ z in D,V z ∂ActualWeldOldArea)≤oldWeldBoxBound*∫ z in D,V z := by
    rw [actual_weld_conformal_integral D hD (hIn.trans hbox),←integral_const_mul]
    exact setIntegral_mono_on (hInt _ (hw.mul hVR.continuousOn))
      (hInt _ (hVR.const_mul oldWeldBoxBound).continuousOn) hD
      (fun z hz => mul_le_mul_of_nonneg_right
        (original_old_weld_weight_bound (hbox (hIn hz))).2 (sq_nonneg _))
  have he :
      (∫ z in D,4*cornerRad z*(A z+B z) ∂ActualWeldOldArea)=∫ z in D,A z+B z := by
    rw [actual_weld_conformal_integral D hD (hIn.trans hbox)]
    apply setIntegral_congr_fun hD
    intro z hz
    have hr := weld_lower_positive.trans (hbox (hIn hz)).1
    change (1/(4*cornerRad z))*(4*cornerRad z*(A z+B z))=A z+B z
    field_simp [hr.ne']
  have hP : rectInt a b c d V≤2*(b-a)^2*rectInt a b c d A+2*(d-c)^2*rectInt a b c d B :=
    actual_rectangle_poincare hab hcd f X Y hf hX hY hDx hDy
  rw [rectInt_eq_setIntegral hab.le hcd.le _ hVR,rectInt_eq_setIntegral hab.le hcd.le _ hAc,
    rectInt_eq_setIntegral hab.le hcd.le _ hBc] at hP
  have hPA : (∫ z in D,V z) ≤ 2*max ((b-a)^2) ((d-c)^2)*(∫ z in D,A z+B z) := by
    rw [integral_add (hInt _ hAc.continuousOn) (hInt _ hBc.continuousOn),mul_add]
    exact hP.trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
        (integral_nonneg (fun _=>sq_nonneg _)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
        (integral_nonneg (fun _=>sq_nonneg _))))
  have h₀ : 0≤oldWeldBoxBound :=
    inv_nonneg.mpr (mul_nonneg (by norm_num) weld_lower_positive.le)
  change (∫ z in D,V z ∂ActualWeldOldArea) ≤ _*(∫ z in D,4*cornerRad z*(A z+B z) ∂ActualWeldOldArea)
  rw [he,mul_assoc]
  exact hV.trans (mul_le_mul_of_nonneg_left hPA h₀)

theorem actual_old_weld_box_bound_nonnegative : 0≤oldWeldBoxBound :=
  inv_nonneg.mpr (mul_nonneg (by norm_num) weld_lower_positive.le)

#print axioms original_old_weld_weight_bound
#print axioms original_actual_weld_cartesian_box_poincare
#print axioms actual_old_weld_box_bound_nonnegative
end SAQG.Full.Gravity.ProductScreen.WeldPoincare
