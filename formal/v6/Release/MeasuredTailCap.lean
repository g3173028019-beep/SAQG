import Release.MeasuredTimelike
import Mathlib.Tactic

/-! Uniform quantitative Källén majorant for retaining a true high window
of the clamped measure. No released spectral representation is used. -/
namespace SAQG.Release.MeasuredTailCap
open MeasureTheory Set SAQG.Quantum SAQG.Full.Dynamics SAQG.Release.MeasuredTimelike
open scoped ENNReal
noncomputable section

private theorem square_bound {U : ℝ} (hU : 0 ≤ U) (y : ℝ) :
    (boundedMass U y)^2 ≤ U := by
  unfold boundedMass
  rw [Real.sq_sqrt (le_min hU (le_max_left _ _))]
  exact min_le_left _ _

private theorem thresholds_upper {U : ℝ} (hU : 0 ≤ U) (ξ : ResolvedPair) :
    (boundedMass U ξ.1.1+boundedMass U ξ.1.2)^2 ≤ 4*U ∧
    (boundedMass U ξ.1.1-boundedMass U ξ.1.2)^2 ≤ 4*U := by
  have h₁ := square_bound hU ξ.1.1
  have h₂ := square_bound hU ξ.1.2
  have hm : 0 ≤ boundedMass U ξ.1.1 := Real.sqrt_nonneg _
  have hn : 0 ≤ boundedMass U ξ.1.2 := Real.sqrt_nonneg _
  constructor
  · nlinarith [sq_nonneg (boundedMass U ξ.1.1-boundedMass U ξ.1.2)]
  · nlinarith [mul_nonneg hm hn]

theorem uniform_ratio_cap {U s : ℝ} (hU : 0 < U) (hs : 8*U < s) (ξ : ResolvedPair) :
    tailRatio U s ξ ≤ (1-4*U/s)⁻¹ := by
  have hs₀ : 0 < s := by linarith
  have hL : 0 < 1-4*U/s := by
    have h : 4*U/s < 1 := (div_lt_one₀ hs₀).2 (by linarith)
    linarith
  let A := (boundedMass U ξ.1.1+boundedMass U ξ.1.2)^2
  let B := (boundedMass U ξ.1.1-boundedMass U ξ.1.2)^2
  have ht := thresholds_upper hU.le ξ
  have hA : 1-4*U/s ≤ 1-A/s := sub_le_sub_left (div_le_div_of_nonneg_right ht.1 hs₀.le) _
  have hB : 1-4*U/s ≤ 1-B/s := sub_le_sub_left (div_le_div_of_nonneg_right ht.2 hs₀.le) _
  have hprod : (1-4*U/s)^2 ≤ (1-A/s)*(1-B/s) := by
    rw [sq]
    exact mul_le_mul hA hB hL.le (hL.le.trans hA)
  have hpos : 0 ≤ (1-A/s)*(1-B/s) := (sq_nonneg _).trans hprod
  have hR := (Real.le_sqrt hL.le hpos).2 hprod
  exact inv_anti₀ hL hR

/-- Sharp common-cap envelope of the measured s²p_Q representative. -/
theorem highWeight_sharp_cap {U s : ℝ} (hU : 0 < U) (hs : 8*U < s)
    (μ : Measure ResolvedPair) [IsFiniteMeasure μ] :
    highWeight U μ s ≤ 2*μ.real univ/(1-4*U/s) := by
  have hm : Measurable (tailRatio U s) := by
    change Measurable (fun ξ : ResolvedPair =>
      (Real.sqrt ((1-(boundedMass U ξ.1.1+boundedMass U ξ.1.2)^2/s)*
        (1-(boundedMass U ξ.1.1-boundedMass U ξ.1.2)^2/s)))⁻¹)
    unfold boundedMass
    fun_prop
  have hi : Integrable (tailRatio U s) μ := by
    apply Integrable.of_bound hm.aestronglyMeasurable ((1-4*U/s)⁻¹)
    exact ae_of_all _ (fun ξ => by
      have hp : 0 ≤ tailRatio U s ξ := by
        unfold tailRatio
        exact inv_nonneg.mpr (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs,abs_of_nonneg hp]
      exact uniform_ratio_cap hU hs ξ)
  have hh := integral_mono hi (integrable_const ((1-4*U/s)⁻¹)) (uniform_ratio_cap hU hs)
  rw [integral_const,smul_eq_mul] at hh
  unfold highWeight
  rw [ite_eq_left hs]
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

#print axioms uniform_ratio_cap
#print axioms highWeight_sharp_cap

end
end SAQG.Release.MeasuredTailCap
