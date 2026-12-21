import Dynamics.PressureRatioIdentity
import Dynamics.PressureEdge
import Dynamics.Shear
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The measured §25 line really is the positive cut of the same held
four species. Define its measure with the thresholds still present, and
identify its total mass and inverse moment before forming any divider. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open MeasureTheory Set PressureLineMoments PressureGapExpansion
open scoped ENNReal
set_option maxHeartbeats 1200000

def pressureDensity (f : ℝ→ℝ) (s : ℝ) : ℝ := f s/(2*Real.pi*s^2)

def heldSpeciesPressureMeasure (f : ℝ→ℝ) (y : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (4*y))).withDensity (fun s => ENNReal.ofReal (pressureDensity f s))

theorem held_species_pressure_integral (f : ℝ→ℝ) (y : ℝ)
    (hf : Measurable f) (hp : ∀ s,4*y<s → 0≤f s) (g : ℝ→ℝ) :
    (∫ s,g s ∂heldSpeciesPressureMeasure f y) =
      ∫ s in Ioi (4*y), pressureDensity f s*g s := by
  have hm : Measurable (fun s => ENNReal.ofReal (pressureDensity f s)) := by
    unfold pressureDensity
    fun_prop
  unfold heldSpeciesPressureMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=4*y))] with s hs
  have hh : 0≤pressureDensity f s :=
    div_nonneg (hp s hs) (by positivity)
  rw [ENNReal.toReal_ofReal hh,smul_eq_mul]

theorem held_species_pressure_mass (f : ℝ→ℝ) (y : ℝ)
    (hf : Measurable f) (hp : ∀ s,4*y<s → 0≤f s) :
    (heldSpeciesPressureMeasure f y).real univ=pressureMoment f y 2 := by
  simpa only [integral_const,smul_eq_mul,mul_one,pressureDensity,pressureMoment] using
    held_species_pressure_integral f y hf hp (fun _ => (1:ℝ))

def heldSpeciesPressure (f : ℝ→ℝ) (y : ℝ) (hy : 0<y)
    (hf : Measurable f) (hp : ∀ s,4*y<s → 0≤f s)
    (hMass : pressureMoment f y 2 ≠ 0) : PositiveShearMeasure where
  mu := heldSpeciesPressureMeasure f y
  finite := by
    apply (isFiniteMeasure_iff _).2
    apply lt_top_iff_ne_top.2
    intro h
    apply hMass
    rw [← held_species_pressure_mass f y hf hp,Measure.real,h,ENNReal.toReal_top]
  minGap := 4*y
  gap_pos := by positivity
  gap := by
    have H : ∀ᵐ s ∂(volume.restrict (Ioi (4*y))),4*y≤s :=
      (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=4*y))).mono fun _ hs => hs.le
    exact (withDensity_absolutelyContinuous _ _).ae_le H

theorem held_species_pressure_inverse_moment (f : ℝ→ℝ) (y : ℝ) (hy : 0<y)
    (hf : Measurable f) (hp : ∀ s,4*y<s → 0≤f s) :
    (∫ s,s⁻¹ ∂heldSpeciesPressureMeasure f y)=pressureMoment f y 3 := by
  rw [held_species_pressure_integral f y hf hp]
  unfold pressureMoment pressureDensity
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=4*y))] with s hs
  have hsn : s≠0 := (show 0<s from (show 0<4*y by positivity).trans hs).ne'
  field_simp [hsn,Real.pi_ne_zero]

private theorem scalar_cut_measurable (y : ℝ) : Measurable (scalarCut y) := by
  unfold scalarCut speed
  fun_prop

private theorem majorana_cut_measurable (y : ℝ) : Measurable (majoranaCut y) := by
  unfold majoranaCut speed
  fun_prop

def positiveScalarPressure (y : ℝ) (hy : 0<y) : PositiveShearMeasure :=
  heldSpeciesPressure (scalarCut y) y hy (scalar_cut_measurable y)
    (fun s hs => div_nonneg (by positivity)
      (mul_nonneg ((show 0<4*y by positivity).trans hs).le (Real.sqrt_nonneg _)))
    (by rw [(actual_scalar_pressure_moments y hy).1]; positivity)

def positiveMajoranaPressure (y : ℝ) (hy : 0<y) : PositiveShearMeasure :=
  heldSpeciesPressure (majoranaCut y) y hy (majorana_cut_measurable y)
    (fun _ _ => div_nonneg (mul_nonneg hy.le (Real.sqrt_nonneg _)) (by norm_num))
    (by rw [(actual_majorana_pressure_moments y hy).1]; positivity)

theorem positive_scalar_pressure_moments (y : ℝ) (hy : 0<y) :
    let P := positiveScalarPressure y hy
    P.mu.real univ=pressureMoment (scalarCut y) y 2 ∧
      (∫ s,s⁻¹ ∂P.mu)=pressureMoment (scalarCut y) y 3 :=
  ⟨held_species_pressure_mass _ _ (scalar_cut_measurable y)
    (fun s hs => div_nonneg (by positivity)
      (mul_nonneg ((show 0<4*y by positivity).trans hs).le (Real.sqrt_nonneg _))),
   held_species_pressure_inverse_moment _ _ hy (scalar_cut_measurable y)
    (fun s hs => div_nonneg (by positivity)
      (mul_nonneg ((show 0<4*y by positivity).trans hs).le (Real.sqrt_nonneg _)))⟩

theorem positive_majorana_pressure_moments (y : ℝ) (hy : 0<y) :
    let P := positiveMajoranaPressure y hy
    P.mu.real univ=pressureMoment (majoranaCut y) y 2 ∧
      (∫ s,s⁻¹ ∂P.mu)=pressureMoment (majoranaCut y) y 3 :=
  ⟨held_species_pressure_mass _ _ (majorana_cut_measurable y)
    (fun _ _ => div_nonneg (mul_nonneg hy.le (Real.sqrt_nonneg _)) (by norm_num)),
   held_species_pressure_inverse_moment _ _ hy (majorana_cut_measurable y)
    (fun _ _ => div_nonneg (mul_nonneg hy.le (Real.sqrt_nonneg _)) (by norm_num))⟩

def pressureMeasureSum (P Q : PositiveShearMeasure) : PositiveShearMeasure where
  mu := P.mu+Q.mu
  finite := by letI := P.finite; letI := Q.finite; infer_instance
  minGap := min P.minGap Q.minGap
  gap_pos := lt_min P.gap_pos Q.gap_pos
  gap := ae_add_measure_iff.mpr
    ⟨P.gap.mono (fun _ hh => (min_le_left _ _).trans hh),
     Q.gap.mono (fun _ hh => (min_le_right _ _).trans hh)⟩

theorem positive_pressure_inverse_integrable (P : PositiveShearMeasure) :
    Integrable (fun s : ℝ => s⁻¹) P.mu := by
  letI := P.finite
  apply (integrable_const (P.minGap⁻¹)).mono' (measurable_id.inv.aestronglyMeasurable)
  filter_upwards [P.gap] with s hs
  change ‖s⁻¹‖ ≤ P.minGap⁻¹
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (P.gap_pos.trans_le hs).le)]
  exact inv_anti₀ P.gap_pos hs

theorem pressure_measure_sum_moments (P Q : PositiveShearMeasure) :
    let R := pressureMeasureSum P Q
    R.mu.real univ=P.mu.real univ+Q.mu.real univ ∧
      (∫ s,s⁻¹ ∂R.mu)=(∫ s,s⁻¹ ∂P.mu)+(∫ s,s⁻¹ ∂Q.mu) := by
  letI := P.finite
  letI := Q.finite
  exact ⟨measureReal_add_apply,integral_add_measure
    (positive_pressure_inverse_integrable P) (positive_pressure_inverse_integrable Q)⟩

def actualQuartetPressureLine (p q r s : ℝ) (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) :
    PositiveShearMeasure :=
  pressureMeasureSum (pressureMeasureSum (positiveScalarPressure p hp) (positiveScalarPressure q hq))
    (pressureMeasureSum (positiveMajoranaPressure r hr) (positiveMajoranaPressure s hs))

theorem actual_quartet_line_weights (p q r s : ℝ) (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) :
    let P := actualQuartetPressureLine p q r s hp hq hr hs
    P.mu.real univ=1/(4*Real.pi) ∧
      (∫ u,u⁻¹ ∂P.mu)=1/(60*Real.pi)*(1/p+1/q)+1/(240*Real.pi)*(1/r+1/s) := by
  intro P
  rcases positive_scalar_pressure_moments p hp with ⟨hp₂,hp₃⟩
  rcases positive_scalar_pressure_moments q hq with ⟨hq₂,hq₃⟩
  rcases positive_majorana_pressure_moments r hr with ⟨hr₂,hr₃⟩
  rcases positive_majorana_pressure_moments s hs with ⟨hs₂,hs₃⟩
  dsimp only [P,actualQuartetPressureLine]
  constructor
  · repeat rw [(pressure_measure_sum_moments _ _).1]
    rw [hp₂,hq₂,hr₂,hs₂]
    simpa only [add_assoc] using quartet_mass_independent_pressure p q r s hp hq hr hs
  · repeat rw [(pressure_measure_sum_moments _ _).2]
    rw [hp₃,hq₃,hr₃,hs₃,(actual_scalar_pressure_moments p hp).2,
      (actual_scalar_pressure_moments q hq).2,(actual_majorana_pressure_moments r hr).2,
      (actual_majorana_pressure_moments s hs).2]
    field_simp [Real.pi_ne_zero,hp.ne',hq.ne',hr.ne',hs.ne']
    <;> ring

def actualShiftedQuartetPressureLine (y a b : ℝ) (hy : 0<y) (ha : 0≤a) (hb : 0≤b) :
    PositiveShearMeasure :=
  actualQuartetPressureLine (y+a) (y+b) y (y+(a+b)) (by positivity) (by positivity) hy (by positivity)

theorem actual_shifted_quartet_measure_moments (y a b : ℝ) (hy : 0<y) (ha : 0≤a) (hb : 0≤b) :
    let P := actualShiftedQuartetPressureLine y a b hy ha hb
    P.mu.real univ=quartetMoment y a b 1 2 ∧
      (∫ u,u⁻¹ ∂P.mu)=quartetMoment y a b 1 3 := by
  intro P
  rcases positive_scalar_pressure_moments (y+a) (by positivity) with ⟨hp₂,hp₃⟩
  rcases positive_scalar_pressure_moments (y+b) (by positivity) with ⟨hq₂,hq₃⟩
  rcases positive_majorana_pressure_moments y hy with ⟨hr₂,hr₃⟩
  rcases positive_majorana_pressure_moments (y+(a+b)) (by positivity) with ⟨hs₂,hs₃⟩
  dsimp only [P,actualShiftedQuartetPressureLine,actualQuartetPressureLine]
  constructor
  · repeat rw [(pressure_measure_sum_moments _ _).1]
    rw [hp₂,hq₂,hr₂,hs₂]
    simp [quartetMoment,add_assoc]
  · repeat rw [(pressure_measure_sum_moments _ _).2]
    rw [hp₃,hq₃,hr₃,hs₃]
    simp [quartetMoment,add_assoc]

#print axioms held_species_pressure_integral
#print axioms actual_quartet_line_weights
#print axioms actual_shifted_quartet_measure_moments
end SAQG.Full.Dynamics.PressureShare
