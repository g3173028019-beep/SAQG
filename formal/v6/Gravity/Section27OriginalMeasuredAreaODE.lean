import Gravity.Section27GeneralAreaODE
import Gravity.Section27QuietArea
import Gravity.Section27ActualCompactRefinement
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The §27 mean area ODE is driven by the actual quiet-area normalized
measurement of a prescribed jointly continuous pulse. No regularity of
the contrast elliptic solution or continuation through a caustic is used.
Module independently re-derived after reset. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace SAQG.Full.Gravity.ProductScreen.AreaODE

local instance measuredAreaMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance measuredAreaBorel : BorelSpace FourCoreScreen := ⟨rfl⟩
local instance measuredAreaCompact : CompactSpace FourCoreScreen :=
  CoverPoincare.actual_four_core_screen_compact

theorem original_actual_prescribed_quiet_mean_continuous
    (P : ℝ×FourCoreScreen → ℝ) (hP : Continuous P) :
    Continuous (fun u => quietMean actualFourCoreQuietArea (fun p => P (u,p))) := by
  have hPt (u : ℝ) : Continuous (fun p : FourCoreScreen => P (u,p)) :=
    hP.comp (continuous_const.prodMk continuous_id)
  apply Continuous.div_const
  apply continuous_iff_continuousAt.mpr
  intro t
  have hk : IsCompact (Icc (t-1) (t+1) ×ˢ (univ : Set FourCoreScreen)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C,hC⟩ := hk.bddAbove_image hP.norm.continuousOn
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall (fun u => (hPt u).measurable.aestronglyMeasurable)
  · refine ⟨C,?_⟩
    filter_upwards [Icc_mem_nhds (show t-1<t by linarith) (show t<t+1 by linarith)] with u hu
    exact ae_of_all _ fun p => hC ⟨(u,p),⟨hu,mem_univ _⟩,rfl⟩
  · exact ae_of_all _ fun p =>
      (hP.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto

theorem original_actual_prescribed_closed_pulse_local_area
    (F u₀ : ℝ) (P : ℝ × FourCoreScreen → ℝ) (hF : 0<F) (hP : Continuous P) :
    ∃ d>0, d≤1 ∧
      ∃ A : ℝ→ℝ, ContDiffOn ℝ 2 A (Ioo (u₀-d) (u₀+d)) ∧ A u₀=1 ∧ deriv A u₀=0 ∧
        ∀ u∈Ioo (u₀-d) (u₀+d),
          (1/2≤A u ∧ A u≤3/2 ∧ |deriv A u|≤1/2) ∧
          -4*F*A u*deriv (deriv A) u = quietMean actualFourCoreQuietArea (fun p => P (u,p)) := by
  let Q : ℝ→ℝ := fun u=>quietMean actualFourCoreQuietArea (fun p=>P (u,p))
  have hQ : Continuous Q := original_actual_prescribed_quiet_mean_continuous P hP
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (K := Icc (u₀-1) (u₀+1)) hQ.abs.continuousOn
  have hB (u : ℝ) (hu : u∈Icc (u₀-1) (u₀+1)) : |Q u|≤max 0 C :=
    (hC ⟨u,hu,rfl⟩).trans (le_max_right _ _)
  refine ⟨meanAreaDuration F (max 0 C), original_mean_area_time_positive F _ hF (le_max_left _ _),
    min_le_left _ _,?_⟩
  exact original_prescribed_mean_positive_area_local F (max 0 C) u₀ Q hF (le_max_left _ _) hQ hB

#print axioms original_actual_prescribed_quiet_mean_continuous
#print axioms original_actual_prescribed_closed_pulse_local_area
end SAQG.Full.Gravity.ProductScreen.AreaODE
