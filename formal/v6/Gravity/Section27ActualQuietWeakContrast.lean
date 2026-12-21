import Gravity.Section27ActualContrastWeakAssembly
import Gravity.Section27SharedCapFlatPoincare
import Gravity.Section27SharedEdgeWeldPoincare

/-! Original §27 lines 7549–7556: actual fixed-quiet-screen contrast
equation with independently prescribed continuous P and F>0.
The tagged atlas dispatch is discharged on the same actual nested
boxes, scalar core, area measure, and inverse metric. The conclusion
is the unique mean-zero solution on the completed covector graph,
not a claimed classical smooth solution to the strong PDE. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace
namespace SAQG.Full.Gravity.ProductScreen
open NativeBoxLocal

local instance quietWeakContrastMeasure : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance quietWeakContrastBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

theorem actual_original_native_box_dispatch : ActualNativeBoxDispatch := by
  intro p W hTag
  unfold ActualIsOriginalBox at hTag
  cases hChart : W.native.chart with
  | cap v => exact original_actual_shared_cap_box_poincare W v (by simpa only [hChart,actualOriginalOpenData] using hTag)
  | flat s => exact original_actual_shared_flat_box_poincare W s (by simpa only [hChart,actualOriginalOpenData] using hTag)
  | edge k s => exact original_actual_shared_edge_box_poincare W k s (by simpa only [hChart,actualOriginalOpenData] using hTag)
  | weld v => exact original_actual_shared_weld_box_poincare W v (by simpa only [hChart,actualOriginalOpenData] using hTag)

/-- There is no assumed atlas, local estimate, or global coercivity
left in this statement. Its only independent data are F>0 and the
original continuous transverse pulse profile. -/
theorem original_actual_quiet_screen_weak_contrast
    (F : ℝ) (hF : 0<F) (P : ActualContinuousHeight) :
    ∃ J : Finset FourCoreScreen,∃ W : ∀ p : J,ActualNativeBoxAt p.val,
      ∃ hCov : ∀ p,∃ i : J,p∈(W i).tracePatch.region,
      let μ := actualFourCoreQuietArea
      let d := actualLinearCovectorTrace (fun p=>(W p).tracePatch) hCov
      let E := WeakEnergy.completedMeanZero μ actualSmoothHeightL2Core d
      (∀ u v : actualSmoothHeightL2Core,
        (fun x=>⟪d u x,d v x⟫_ℝ)=ᵐ[μ] actualPhysicalDirichletPair u v) ∧
      (∃! z : E,
        (∫ x,(WeakEnergy.potential μ actualSmoothHeightL2Core d z) x ∂μ)=0 ∧
        ∀ v : E,
          F*(∫ x,⟪(WeakEnergy.energyGradient μ actualSmoothHeightL2Core d z) x,
                    (WeakEnergy.energyGradient μ actualSmoothHeightL2Core d v) x⟫_ℝ ∂μ)=
            ∫ x,(P x-quietMean μ P)*(WeakEnergy.potential μ actualSmoothHeightL2Core d v) x ∂μ) :=
  actual_quiet_mean_zero_contrast_completed_atlas actual_original_native_box_dispatch F hF P

#print axioms actual_original_native_box_dispatch
#print axioms original_actual_quiet_screen_weak_contrast
end SAQG.Full.Gravity.ProductScreen
end
