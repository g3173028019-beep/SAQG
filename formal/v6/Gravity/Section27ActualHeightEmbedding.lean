import Gravity.Section27ActualCompactRefinement
import Gravity.Section27WeakEnergyInverse
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Actual scalar heights embedded faithfully into the one existing
weak-energy HeightL2 on the genuine quiet area. This is not a second
gradient or a declaration of the global smooth atlas core. When that
core's true native chart restrictions are supplied, equality in L²
already forces equality of the continuous representatives and every
native pullback. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen

local instance heightEmbeddingMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance heightEmbeddingBorel : BorelSpace FourCoreScreen := ⟨rfl⟩
local instance heightEmbeddingCompact : CompactSpace FourCoreScreen := CoverPoincare.actual_four_core_screen_compact

abbrev ActualContinuousHeight := C(FourCoreScreen,ℝ)

/-- Use Mathlib's existing linear continuous-to-L² inclusion on the
actual compact four-core screen and its original quiet area. -/
def actualHeightEmbedding :
    ActualContinuousHeight →L[ℝ] WeakEnergy.HeightL2 actualFourCoreQuietArea :=
  ContinuousMap.toLp 2 actualFourCoreQuietArea ℝ

theorem actual_height_embedding_represents_height (H : ActualContinuousHeight) :
    (actualHeightEmbedding H : WeakEnergy.HeightL2 actualFourCoreQuietArea)
      =ᵐ[actualFourCoreQuietArea] H :=
  ContinuousMap.coeFn_toLp actualFourCoreQuietArea H

theorem actual_continuous_heights_ae_eq_iff_eq (H K : ActualContinuousHeight) :
    ((H : FourCoreScreen→ℝ) =ᵐ[actualFourCoreQuietArea] K) ↔ H=K := by
  rw [H.continuous.ae_eq_iff_eq actualFourCoreQuietArea K.continuous]
  exact DFunLike.coe_fn_eq

theorem actual_height_embedding_injective : Function.Injective actualHeightEmbedding :=
  ContinuousMap.toLp_injective actualFourCoreQuietArea

/-- No choice of a different representative can change a genuine
coordinate pullback; this is the descending scalar identity needed
before any chart derivative can be assembled in the gradient trace. -/
theorem actual_equal_height_native_pullback {H K : ActualContinuousHeight}
    (h : actualHeightEmbedding H=actualHeightEmbedding K)
    (nativeChartInverse : (ℝ×ℝ)→FourCoreScreen) :
    (fun q=>H (nativeChartInverse q))=(fun q=>K (nativeChartInverse q)) := by
  rw [actual_height_embedding_injective h]

theorem actual_height_embedding_area_mean_numerator (H : ActualContinuousHeight) :
    WeakEnergy.areaMeanNumerator actualFourCoreQuietArea (actualHeightEmbedding H)=
      ∫ x,H x ∂actualFourCoreQuietArea := by
  rw [WeakEnergy.actual_area_mean_numerator]
  exact integral_congr_ae (actual_height_embedding_represents_height H)

#print axioms actual_height_embedding_represents_height
#print axioms actual_continuous_heights_ae_eq_iff_eq
#print axioms actual_height_embedding_injective
#print axioms actual_equal_height_native_pullback
#print axioms actual_height_embedding_area_mean_numerator
end SAQG.Full.Gravity.ProductScreen
end
