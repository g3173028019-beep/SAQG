import Dynamics.RingUniformHolonomyGround
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! §23, lines 6928–6929: cancellation of the PREPARED mean stress
does not eliminate real pressure fluctuations. The measured flux
readout of a two-sector preparation is treated separately in
flux_sector_preparation_strict_variance. -/
namespace SAQG.Full.Dynamics
open Set MeasureTheory Filter SAQG.Quantum
noncomputable section
set_option maxHeartbeats 1050000

private theorem ringPressureAbsoluteImages (P : PositiveRingHeat) (l : ℝ) (hl : 0<l) :
    Summable (fun w : ℤ => ‖ringPressureImage P w l‖) := by
  have h := windingPressure_summable P 0 l hl
  have he (w : ℤ) : ‖ringPressureImage P w l‖=ringPressureImage P w l :=
    Real.norm_of_nonneg (ringPressureImage_nonneg P w l hl)
  simp_rw [he]
  simpa only [mul_zero,Real.cos_zero,one_mul] using h

theorem original_holonomy_pressure_first_cosine_pos
    (P : PositiveRingHeat) (l : ℝ) (hl : 0<l) :
    0<uniformHolonomyAverage (fun θ => ringAxialNullStress P θ l*Real.cos θ) := by
  simp_rw [ringAxialNullStress_image_sum P _ l hl,mul_assoc]
  rw [uniformHolonomyAverage_scale,
    uniformHolonomy_winding_first_cosine _ (ringPressureAbsoluteImages P l hl)]
  refine mul_pos (by positivity) (div_pos ?_ (by norm_num))
  exact add_pos_of_pos_of_nonneg (ringPressureImage_pos P 1 one_ne_zero l hl)
    (ringPressureImage_nonneg P (-1) l hl)

theorem original_uniform_holonomy_nullStress_variance_pos
    (P : PositiveRingHeat) (l : ℝ) (hl : 0<l) :
    0<uniformHolonomyAverage (fun θ => (ringAxialNullStress P θ l)^2) := by
  let τ := fun θ => ringAxialNullStress P θ l
  have hC : Continuous τ := by
    simp_rw [τ,ringAxialNullStress_image_sum P _ l hl]
    apply Continuous.const_mul
    apply continuous_tsum (fun w => by fun_prop) (ringPressureAbsoluteImages P l hl)
    intro w θ
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hInt : Integrable (fun θ => (τ θ)^2) holonomyVolume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le holonomyPeriod_pos.le).mp
      ((hC.pow 2).intervalIntegrable _ _)
  change 0<(∫ θ,(τ θ)^2 ∂holonomyVolume)/holonomyPeriod
  apply div_pos _ holonomyPeriod_pos
  by_contra hn
  have hz : (∫ θ,(τ θ)^2 ∂holonomyVolume)=0 :=
    le_antisymm (le_of_not_gt hn) (integral_nonneg (fun θ => sq_nonneg (τ θ)))
  have hAE := (integral_eq_zero_iff_of_nonneg (fun θ => sq_nonneg (τ θ)) hInt).mp hz
  have hProd : (fun θ => τ θ*Real.cos θ)=ᵐ[holonomyVolume] 0 := by
    filter_upwards [hAE] with θ hθ
    have hh : (τ θ)^2=0 := hθ
    have he : τ θ=0 := by
      by_contra hne
      exact (sq_pos_of_ne_zero hne).ne' hh
    exact (by simp [he])
  have hPos := original_holonomy_pressure_first_cosine_pos P l hl
  change 0<(∫ θ,τ θ*Real.cos θ ∂holonomyVolume)/holonomyPeriod at hPos
  rw [integral_eq_zero_of_ae hProd,zero_div] at hPos
  exact (lt_irrefl _ hPos)

#print axioms original_holonomy_pressure_first_cosine_pos
#print axioms original_uniform_holonomy_nullStress_variance_pos
end
end SAQG.Full.Dynamics
