import Dynamics.Section16PoleTail
import Dynamics.Section16PoleDensityMeasure

/-! The physically normalized §16 oscillator measure really is
ρₚ(s) ds/(2πs²), with ρₚ from the four actual loaded spectral traces.
One ν and one common physical prefactor are used throughout. -/
namespace SAQG.Full.Dynamics.Section16PoleFullDensity
open Set Filter MeasureTheory SAQG.Quantum
open Section16PoleMeasure Section16PoleDensity Section16PoleDensityMeasure
open Section16PoleOnset Section16PoleTail Section16PoleTracePositive Section16ScalarCut
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1250000

private theorem absorptionFactor_nonneg (s y : ℝ) : 0≤absorptionFactor s y := by
  unfold absorptionFactor
  split
  · positivity
  · exact le_rfl

private theorem singleDensity_from_factor (s y : ℝ) (hy : 0<y) (hs : 0<s) :
    singleDensity y s=ENNReal.ofReal (2*absorptionFactor s y/s^2) := by
  by_cases h : 4*y<s
  · let D := 2*oneBranchPairDensity (Real.sqrt y) (Real.sqrt y) 1 s
    have hDt : D≠∞ := (ENNReal.mul_lt_top (by norm_num)
      (show oneBranchPairDensity (Real.sqrt y) (Real.sqrt y) 1 s<∞ from ENNReal.ofReal_lt_top)).ne
    have hC : 0<2*Real.pi*s^2 := by positivity
    have H := collective_single_absorption y s hy h
    change 2*Real.pi*s^2*D.toReal=4*Real.pi/(Real.sqrt (1-4*y/s)) at H
    have HE : D.toReal=(4*Real.pi/Real.sqrt (1-4*y/s))/(2*Real.pi*s^2) :=
      (eq_div_iff hC.ne').2 (by simpa only [mul_comm] using H)
    rw [singleDensity,ite_eq_left h,absorptionFactor,ite_eq_left h]
    change D=_
    rw [← ENNReal.ofReal_toReal hDt,HE]
    congr 1
    have hA : 0<1-4*y/s := sub_pos.2 ((div_lt_iff₀ hs).2 (by simpa only [one_mul] using h))
    field_simp [hs.ne',Real.pi_ne_zero,(Real.sqrt_pos.2 hA).ne']
    norm_num
  · simp [singleDensity,absorptionFactor,h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem mixedDensity_from_factor (S : SpectralPort ι) (δ x a b s : ℝ)
    (hd : 0<δ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hs : 0<s) (hg : ∀ i, δ≤S.mass i^2) :
    mixedDensity (axialGapMeasure S x a b) s =
      ENNReal.ofReal (2*(∫ y, absorptionFactor s y ∂axialGapMeasure S x a b)/s^2) := by
  let μ := axialGapMeasure S x a b
  have H : Integrable (absorptionFactor s) μ := by
    change Integrable (fun y=>absorptionFactor s y) μ
    simp_rw [exact_scaled_cut s _ hs]
    exact (actual_collective_cut_integrable S x a b δ (s/4) hx ha hb hd.le hg).const_mul _
  have HH : Integrable (fun y=>2*absorptionFactor s y/s^2) μ := (H.const_mul 2).div_const _
  have HN : 0≤ᵐ[μ] (fun y=>2*absorptionFactor s y/s^2) :=
    .of_forall (fun y=>div_nonneg (mul_nonneg (by norm_num) (absorptionFactor_nonneg s y)) (sq_nonneg _))
  have E : mixedDensity μ s=∫⁻ y, ENNReal.ofReal (2*absorptionFactor s y/s^2) ∂μ := by
    unfold mixedDensity
    apply lintegral_congr_ae
    filter_upwards [axialGapMeasure_gap S x a b δ hg] with y hy
    exact singleDensity_from_factor s y (hd.trans_le hy) hs
  rw [E,← ofReal_integral_eq_lintegral_ofReal HH HN]
  simp only [div_eq_mul_inv,integral_mul_const,integral_const_mul,μ]

def literalAbsorptionDensity (S : SpectralPort ι) (M x a b : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (s : ℝ) : ℝ≥0∞ :=
  if 0<s then ENNReal.ofReal (poleTraceDensity S M x a b hx ha hb s/(2*Real.pi*s^2)) else 0

private theorem literalAbsorptionDensity_measurable (S : SpectralPort ι) (M x a b : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) :
    Measurable (literalAbsorptionDensity S M x a b hx ha hb) := by
  unfold literalAbsorptionDensity
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  unfold poleTraceDensity traceWeight phi
  fun_prop

theorem actual_pole_density_as_rho_over_frequency (S : SpectralPort ι) (M δ x a b : ℝ)
    (hM : 0≤M) (hd : 0<δ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hg : ∀ i, δ≤S.mass i^2) :
    ENNReal.ofReal (M/(32*Real.pi^2)) • (actualPoleMeasure S x a b δ hd hg).mu =
      volume.withDensity (literalAbsorptionDensity S M x a b hx ha hb) := by
  let μ := axialGapMeasure S x a b
  let B := ENNReal.ofReal (M/(32*Real.pi^2))
  let R := literalAbsorptionDensity S M x a b hx ha hb
  have hR : Measurable R := literalAbsorptionDensity_measurable S M x a b hx ha hb
  have hD : Measurable (mixedDensity μ) := singleDensity_joint_measurable.lintegral_prod_left'
  have hEq (s : ℝ) : B*mixedDensity μ s=R s := by
    by_cases hs : 0<s
    · unfold R literalAbsorptionDensity
      dsimp only [B]
      rw [ite_eq_left hs,mixedDensity_from_factor S δ x a b s hd hx ha hb hs hg,
        actual_pole_exact_normalized_absorption S M x a b δ s hx ha hb hd.le hs hg,
        ← ENNReal.ofReal_mul (div_nonneg hM (by positivity) : 0≤M/(32*Real.pi^2))]
      congr 1
      field_simp [Real.pi_ne_zero,hs.ne']
      ring
    · have hZ : mixedDensity μ s=0 := by
        unfold mixedDensity
        have hSM : Measurable (fun y : ℝ=>singleDensity y s) :=
          singleDensity_joint_measurable.comp measurable_prodMk_right
        rw [lintegral_eq_zero_iff hSM]
        filter_upwards [axialGapMeasure_gap S x a b δ hg] with y hy
        exact ite_eq_right (show ¬4*y<s from fun h=>hs (by linarith))
      rw [hZ,mul_zero]
      exact (ite_eq_right hs).symm
  change B • (actualPoleMeasure S x a b δ hd hg).mu=volume.withDensity R
  rw [actual_pole_measure_is_mixed_density S x a b δ hd hg]
  ext A hA
  rw [smul_apply,smul_eq_mul,withDensity_apply _ hA,withDensity_apply _ hA,
    ← lintegral_const_mul _ hD]
  exact lintegral_congr hEq

#print axioms mixedDensity_from_factor
#print axioms actual_pole_density_as_rho_over_frequency
end
end SAQG.Full.Dynamics.Section16PoleFullDensity
