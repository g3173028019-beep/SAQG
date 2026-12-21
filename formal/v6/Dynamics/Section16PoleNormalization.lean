import Dynamics.Section16PoleFrequency

/-! Literal prefactor and curvature in the original Eq. pole:measure.
The y-law here may be the already verified unnormalized axialGapMeasure
of total mass a*b. -/
namespace SAQG.Full.Dynamics.Section16PoleNormalization
open MeasureTheory Filter Set SAQG.Full.Dynamics.Section16PoleFrequency
noncomputable section
set_option maxHeartbeats 930000

def vacuumMode (k y : ℝ) : ℝ := -(oscillatorEnergy y k)/2
def vacuumSlope (k y : ℝ) : ℝ := -1/(4*oscillatorEnergy y k)

theorem vacuum_mode_derivative (k y : ℝ) (hy : 0<y) :
    HasDerivAt (vacuumMode k) (vacuumSlope k y) y := by
  have hk : 0<k^2+y := by positivity
  have he : HasDerivAt (fun z : ℝ=>k^2+z) 1 y := (hasDerivAt_id y).const_add (k^2)
  have H := (((Real.hasDerivAt_sqrt hk.ne').comp y he).neg).div_const 2
  change HasDerivAt (vacuumMode k) _ y at H
  convert H using 1
  unfold vacuumSlope oscillatorEnergy
  field_simp [(Real.sqrt_pos.2 hk).ne']
  ring

theorem vacuum_squared_gap_curvature (k y : ℝ) (hy : 0<y) :
    HasDerivAt (vacuumSlope k) (1/(8*(oscillatorEnergy y k)^3)) y := by
  have hk : 0<k^2+y := by positivity
  have he : HasDerivAt (fun z : ℝ=>k^2+z) 1 y := (hasDerivAt_id y).const_add (k^2)
  have H := ((hasDerivAt_const y (-1:ℝ)).div
    (((Real.hasDerivAt_sqrt hk.ne').comp y he).const_mul 4)
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hk).ne'))
  change HasDerivAt (vacuumSlope k) _ y at H
  convert H using 1
  unfold oscillatorEnergy
  simp only [Function.comp_apply]
  field_simp [(Real.sqrt_pos.2 hk).ne']
  ring

def physicalOscillatorProbe (ν : Measure ℝ) (M : ℝ) (b₀ : ℝ→ℝ) : ℝ :=
  M/(4*Real.pi) * ∫ y, (∫ k : ℝ,
    (1/(2*Real.pi))*(b₀ (oscillatorFrequency y k)/(8*(oscillatorEnergy y k)^3))) ∂ν

theorem oscillator_pole_measure_normalization (ν : Measure ℝ) (M : ℝ) (b₀ : ℝ→ℝ)
    (hg : ∀ᵐ y ∂ν, 0<y) :
    physicalOscillatorProbe ν M b₀ =
      M/(32*Real.pi^2)*∫ y, (∫ u in Ioo (0:ℝ) 1, b₀ (y/parameterFraction u)/y) ∂ν := by
  unfold physicalOscillatorProbe
  have hE : (∫ y, (∫ k : ℝ,
       (1/(2*Real.pi))*(b₀ (oscillatorFrequency y k)/(8*(oscillatorEnergy y k)^3))) ∂ν) =
      ∫ y, (1/(8*Real.pi))*(∫ u in Ioo (0:ℝ) 1, b₀ (y/parameterFraction u)/y) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hg] with y hy
    rw [integral_const_mul,oscillator_measure_chart y hy b₀]
    have h : (∫ u in Ioo (0:ℝ) 1, b₀ (y/parameterFraction u)/(4*y)) =
        (1/4)*(∫ u in Ioo (0:ℝ) 1, b₀ (y/parameterFraction u)/y) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u _
      field_simp [hy.ne']
    rw [h]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hE,integral_const_mul]
  field_simp [Real.pi_ne_zero]
  ring

#print axioms vacuum_squared_gap_curvature
#print axioms oscillator_pole_measure_normalization
end
end SAQG.Full.Dynamics.Section16PoleNormalization
