import Dynamics.PressureShareMeasuredLine
import Dynamics.PairDensity

/-! The weak-shift collision is a complete equality of the genuinely
normalized spectral measures at the unloaded equal gap, not only a
coincidence of the first inverse moment. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open MeasureTheory Set PressureLineMoments
open scoped ENNReal
set_option maxHeartbeats 1100000

theorem original_unloaded_line_phase_same_normalized_measure (y : ℝ) (hy : 0<y) :
    let L := actualQuartetPressureLine y y y y hy hy hy hy
    ENNReal.ofReal (4*Real.pi) • L.mu = pairSpectrumMeasure (Real.sqrt y) (Real.sqrt y) y := by
  intro L
  let μ := volume.restrict (Ioi (4*y))
  let f := fun s => ENNReal.ofReal (pressureDensity (scalarCut y) s)
  let g := fun s => ENNReal.ofReal (pressureDensity (majoranaCut y) s)
  have hf : Measurable f := by unfold f pressureDensity scalarCut speed; fun_prop
  have hg : Measurable g := by unfold g pressureDensity majoranaCut speed; fun_prop
  have H : L.mu = μ.withDensity ((f+f)+(g+g)) := by
    change (μ.withDensity f+μ.withDensity f)+(μ.withDensity g+μ.withDensity g) = _
    rw [← withDensity_add_left hf f,← withDensity_add_left hg g,← withDensity_add_left (hf.add hf) (g+g)]
  have ht : (Real.sqrt y+Real.sqrt y)^2=4*y := by
    linear_combination 4*Real.sq_sqrt hy.le
  rw [H,← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    pair_spectrum_density _ _ _ (Real.sqrt_pos.mpr hy) (Real.sqrt_pos.mpr hy),ht]
  change μ.withDensity _ = μ.withDensity _
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=4*y))] with s hs
  have hs' : 4*y<s := hs
  have hS : 0<s := (show 0<4*y by positivity).trans hs'
  have hV : 0<speed y s := Real.sqrt_pos.2 (sub_pos.mpr ((div_lt_one hS).2 hs'))
  have hf₀ : 0≤pressureDensity (scalarCut y) s := by
    unfold pressureDensity scalarCut
    positivity
  have hg₀ : 0≤pressureDensity (majoranaCut y) s := by
    unfold pressureDensity majoranaCut
    positivity
  have hD : pairDiscriminant (Real.sqrt y) (Real.sqrt y) s=s^2*(1-4*y/s) := by
    unfold pairDiscriminant
    rw [ht,sub_self,zero_pow (by decide : (2:ℕ)≠0),sub_zero]
    field_simp [hS.ne'] <;> ring
  have hsD : Real.sqrt (pairDiscriminant (Real.sqrt y) (Real.sqrt y) s) = s*speed y s := by
    rw [hD,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hS.le]
    rfl
  change ENNReal.ofReal (4*Real.pi)*((f s+f s)+(g s+g s)) =
    (2:ENNReal)*ENNReal.ofReal (y/(s*Real.sqrt (pairDiscriminant (Real.sqrt y) (Real.sqrt y) s)))
  unfold f g
  rw [← ENNReal.ofReal_add hf₀ hf₀,← ENNReal.ofReal_add hg₀ hg₀,
    ← ENNReal.ofReal_add (add_nonneg hf₀ hf₀) (add_nonneg hg₀ hg₀),
    ← ENNReal.ofReal_mul (by positivity : 0≤4*Real.pi),hsD]
  rw [show (2:ENNReal)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  apply congrArg ENNReal.ofReal
  have h := equal_gap_pressure_density y s hy hs'
  unfold pressureDensity
  have he : scalarCut y s/(2*Real.pi*s^2)+scalarCut y s/(2*Real.pi*s^2)+
      (majoranaCut y s/(2*Real.pi*s^2)+majoranaCut y s/(2*Real.pi*s^2)) =
      (2*scalarCut y s+2*majoranaCut y s)/(2*Real.pi*s^2) := by ring
  rw [he,h]
  field_simp [hS.ne',hV.ne',Real.pi_ne_zero] <;> norm_num

theorem original_unloaded_common_first_inverse_moment (y : ℝ) (hy : 0<y) :
    (∫ s,s⁻¹ ∂pairSpectrumMeasure (Real.sqrt y) (Real.sqrt y) y)=1/(6*y) := by
  rw [← original_unloaded_line_phase_same_normalized_measure y hy,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,(actual_quartet_line_weights y y y y hy hy hy hy).2]
  field_simp [hy.ne',Real.pi_ne_zero]
  <;> ring

theorem original_equal_gap_raw_cuts_coincide_after_scaling (y s : ℝ) (hy : 0<y) :
    shiftedPressureCut y 0 0 s = y*(if 4*y<s then (speed y s)⁻¹ else 0) := by
  unfold shiftedPressureCut clampedScalarCut clampedMajoranaCut
  simp only [add_zero]
  by_cases hs : 4*y<s
  · simp only [if_pos hs]
    have he := equal_gap_pressure_density y s hy hs
    rw [← div_eq_mul_inv,← he]
    ring
  · simp [hs]

#print axioms original_unloaded_line_phase_same_normalized_measure
#print axioms original_unloaded_common_first_inverse_moment
#print axioms original_equal_gap_raw_cuts_coincide_after_scaling
end SAQG.Full.Dynamics.PressureShare
