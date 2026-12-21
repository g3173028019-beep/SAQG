import Gravity.Section27WeldQuietArea
import Gravity.Section27ActualScalarCore

/-! On the actual old-coordinate weld annulus, transfer restricted real
integrals through the proven original quiet area. Re-derived after reset. -/
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen.WeldPoincare

local instance weldPoincareMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance weldPoincareBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

def oldWeldIntoQuiet (v : Bool×Bool) : (ℝ×ℝ)→FourCoreScreen :=
  actualScalarChartToScreen (.weld v)

theorem old_weld_into_quiet_measurable (v : Bool×Bool) : Measurable (oldWeldIntoQuiet v) := by
  classical
  have h : Continuous (fun q : OldWeldAnnulus=>((actual_weld_annulus_chart v).symm q).val) :=
    continuous_subtypeVal.comp (actual_weld_annulus_chart v).symm.continuous
  exact h.measurable.dite measurable_const actual_old_weld_annulus_is_open.measurableSet

theorem actual_weld_old_region_pushforward (v : Bool×Bool) {B : Set (ℝ×ℝ)}
    (hB : MeasurableSet B) :
    actualFourCoreQuietArea.restrict (actualWeldOldRegion v B) =
      (ActualWeldOldArea.restrict B).map (oldWeldIntoQuiet v) := by
  ext1 A hA
  have hf := old_weld_into_quiet_measurable v
  rw [Measure.restrict_apply hA,Measure.map_apply hf hA,Measure.restrict_apply (hf hA)]
  have hI : A∩actualWeldOldRegion v B =
      actualWeldOldRegion v ((oldWeldIntoQuiet v ⁻¹' A)∩B) := by
    ext p
    constructor
    · rintro ⟨ha,⟨q,hq,rfl⟩⟩
      refine ⟨q,⟨?_,hq⟩,rfl⟩
      change oldWeldIntoQuiet v (actual_weld_annulus_chart v q).val ∈ A
      rw [oldWeldIntoQuiet,actual_scalar_weld_native_inverse,Homeomorph.symm_apply_apply]
      exact ha
    · rintro ⟨q,⟨ha,hq⟩,rfl⟩
      change oldWeldIntoQuiet v (actual_weld_annulus_chart v q).val∈A at ha
      rw [oldWeldIntoQuiet,actual_scalar_weld_native_inverse,Homeomorph.symm_apply_apply] at ha
      exact ⟨ha,⟨q,hq,rfl⟩⟩
  rw [hI,original_actual_circular_weld_quiet_area_transport v ((hf hA).inter hB)]

theorem original_circular_weld_integral_transport (v : Bool×Bool) {B : Set (ℝ×ℝ)}
    (hB : MeasurableSet B)
    (H : FourCoreScreen→ℝ) (hH : Measurable H) :
    (∫ x in actualWeldOldRegion v B, H x ∂actualFourCoreQuietArea) =
      ∫ q in B, H (oldWeldIntoQuiet v q) ∂ActualWeldOldArea := by
  rw [actual_weld_old_region_pushforward v hB,
    integral_map_of_stronglyMeasurable (old_weld_into_quiet_measurable v) hH.stronglyMeasurable]

theorem actual_weld_conformal_integral (B : Set (ℝ×ℝ))
    (hB : MeasurableSet B) (hsub : B⊆OldWeldAnnulus) (f : (ℝ×ℝ)→ℝ) :
    (∫ q in B,f q ∂ActualWeldOldArea) =
      ∫ q in B,oldWeldChartWeight q*f q := by
  have hW : Measurable oldWeldChartWeight := by
    exact measurable_const.div (actual_corner_radius_continuous.measurable.const_mul 4)
  rw [ActualWeldOldArea,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      hW.ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) _ hB,
    Measure.restrict_restrict_of_subset hsub]
  exact setIntegral_congr_fun hB (fun q hq=>by
    have hq' := hsub hq
    have hR : 0<cornerRad q := (sq_nonneg _ : 0≤weldAnnulusLower).trans_lt hq'.1
    rw [ENNReal.toReal_ofReal (by unfold oldWeldChartWeight; positivity : 0≤oldWeldChartWeight q),
      smul_eq_mul])

#print axioms old_weld_into_quiet_measurable
#print axioms actual_weld_old_region_pushforward
#print axioms original_circular_weld_integral_transport
#print axioms actual_weld_conformal_integral
end SAQG.Full.Gravity.ProductScreen.WeldPoincare
