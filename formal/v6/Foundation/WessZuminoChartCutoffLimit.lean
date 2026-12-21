import Foundation.WessZuminoDuffyMeasure
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Cut off exhausting compact charts without changing the limiting
original simplex or Hopf integral. Domain complement is explicitly
required to be null on the original compact source; all domination
is by the original continuous Cartan density, not the chart Jacobian. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

noncomputable def wzExhaustingChartBump (n : ℕ) : ContDiffBump (0 : Real3) :=
  ⟨(n:ℝ)+1,(n:ℝ)+2,by positivity,by linarith⟩

noncomputable def wzChartCutoffDensity (D : Set Real3) (F : Real3 → Real3)
    (g : Real3 → ℝ) (n : ℕ) : Real3 → ℝ :=
  D.indicator (fun x => wzExhaustingChartBump n (F x)*g x)

theorem wzOriginalDensity_chartCutoff_limit (K D : Set Real3) (hK : IsCompact K)
    (hD : MeasurableSet D) (hnull : (volume : Measure Real3) (K \ D) = 0)
    (F : Real3 → Real3) (hF : ContinuousOn F D) (g : Real3 → ℝ) (hg : Continuous g) :
    Tendsto (fun n => ∫ x in K,wzChartCutoffDensity D F g n x)
      atTop (𝓝 (∫ x in K,g x)) := by
  classical
  let μ : Measure Real3 := volume.restrict K
  have hKg : Integrable g μ := hg.continuousOn.integrableOn_compact hK
  have hmeas (n : ℕ) : AEStronglyMeasurable (wzChartCutoffDensity D F g n) μ := by
    have hC : ContinuousOn (fun x => wzExhaustingChartBump n (F x)*g x) D :=
      (((wzExhaustingChartBump n).continuous.comp_continuousOn hF).mul hg.continuousOn)
    exact (hC.measurable_piecewise continuous_const.continuousOn hD).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖wzChartCutoffDensity D F g n x‖ ≤ ‖g x‖ := by
    filter_upwards [] with x
    by_cases hx : x ∈ D
    · rw [wzChartCutoffDensity,indicator_of_mem hx,norm_mul,Real.norm_of_nonneg (wzExhaustingChartBump n).nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) (wzExhaustingChartBump n).le_one
    · rw [wzChartCutoffDensity,indicator_of_notMem hx,norm_zero]
      exact norm_nonneg _
  have hxD : ∀ᵐ x ∂μ,x ∈ D := by
    have he : ∀ᵐ x ∂(volume : Measure Real3), x ∉ K \ D := compl_mem_ae_iff.2 hnull
    exact (ae_restrict_iff' hK.isClosed.measurableSet).2
      (he.mono (fun x hx hxK => by by_contra hn; exact hx ⟨hxK,hn⟩))
  have hlim : ∀ᵐ x ∂μ,Tendsto (fun n => wzChartCutoffDensity D F g n x) atTop (𝓝 (g x)) := by
    filter_upwards [hxD] with x hx
    obtain ⟨N,hN⟩ := exists_nat_ge ‖F x‖
    have he : (fun n => wzChartCutoffDensity D F g n x) =ᶠ[atTop] fun _ : ℕ => g x := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hR : F x ∈ Metric.closedBall (0:Real3) (wzExhaustingChartBump n).rIn := by
        rw [Metric.mem_closedBall,dist_zero_right]
        change ‖F x‖ ≤ (n : ℝ)+1
        exact hN.trans ((Nat.cast_le.2 hn).trans (by linarith))
      rw [wzChartCutoffDensity,indicator_of_mem hx,
        (wzExhaustingChartBump n).one_of_mem_closedBall hR,one_mul]
    exact (tendsto_congr' he).2 tendsto_const_nhds
  exact tendsto_integral_of_dominated_convergence (fun x => ‖g x‖) hmeas hKg.norm hbound hlim

end SAQG.Foundation.WessZumino
