import Dynamics.RingHeat
import Release.MixedInverse

/-! Original §16 positive record law after the k parametrization.
The first spectral moment diverges on the very same interpolated
physical gap measure; no replacement by the §17 unequal pair law. -/
namespace SAQG.Full.Dynamics.Section16PoleMeasure
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 950000

def inverseDensity (δ y : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((max δ y)⁻¹)

theorem inverseDensity_measurable (δ : ℝ) : Measurable (inverseDensity δ) := by
  unfold inverseDensity
  fun_prop

def weightedGap (ν : Measure ℝ) (δ : ℝ) := ν.withDensity (inverseDensity δ)

theorem weightedGap_finite (ν : Measure ℝ) [IsFiniteMeasure ν] (δ : ℝ) (hd : 0<δ) :
    IsFiniteMeasure (weightedGap ν δ) := by
  refine ⟨?_⟩
  unfold weightedGap
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact lt_of_le_of_lt (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
    (inv_anti₀ hd (le_max_left δ y)))
    (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

def poleFrequency (q : ℝ×ℝ) : ℝ := q.1/parameterFraction q.2

theorem poleFrequency_measurable : Measurable poleFrequency := by
  unfold poleFrequency parameterFraction
  fun_prop

def poleMeasure (ν : Measure ℝ) (δ : ℝ) : Measure ℝ :=
  ((weightedGap ν δ).prod parameterMeasure).map poleFrequency

theorem weightedGap_gap (ν : Measure ℝ) (δ : ℝ) (hg : ∀ᵐ y ∂ν, δ≤y) :
    ∀ᵐ y ∂weightedGap ν δ, δ≤y :=
  (withDensity_absolutelyContinuous ν (inverseDensity δ)).ae_le hg

theorem poleMeasure_gap (ν : Measure ℝ) [IsFiniteMeasure ν] (δ : ℝ) (hd : 0<δ)
    (hg : ∀ᵐ y ∂ν, δ≤y) :
    ∀ᵐ s ∂poleMeasure ν δ, 4*δ≤s := by
  have : IsFiniteMeasure (weightedGap ν δ) := weightedGap_finite ν δ hd
  have hP : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance
  unfold poleMeasure
  rw [ae_map_iff poleFrequency_measurable.aemeasurable (measurableSet_Ici : MeasurableSet (Ici (4*δ)))]
  apply (Measure.ae_prod_iff_ae_ae (poleFrequency_measurable measurableSet_Ici)).2
  filter_upwards [weightedGap_gap ν δ hg] with y hy
  filter_upwards [parameter_ae] with u hu
  have hp : 0<parameterFraction u := mul_pos hu.1 (sub_pos.mpr hu.2)
  apply (le_div_iff₀ hp).2
  have hq : 4*parameterFraction u≤1 := by unfold parameterFraction; nlinarith [sq_nonneg (2*u-1)]
  have H := mul_le_mul_of_nonneg_left hq hd.le
  linarith

def positivePoleMeasure (ν : Measure ℝ) [IsFiniteMeasure ν] (δ : ℝ) (hd : 0<δ)
    (hg : ∀ᵐ y ∂ν, δ≤y) : PositiveShearMeasure where
  mu := poleMeasure ν δ
  finite := by
    have : IsFiniteMeasure (weightedGap ν δ) := weightedGap_finite ν δ hd
    have hP : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance
    unfold poleMeasure
    infer_instance
  minGap := 4*δ
  gap_pos := by positivity
  gap := poleMeasure_gap ν δ hd hg

theorem pole_measure_total_mass (ν : Measure ℝ) (δ : ℝ)
    (hg : ∀ᵐ y ∂ν, δ≤y) :
    poleMeasure ν δ univ = ∫⁻ y, ENNReal.ofReal (y⁻¹) ∂ν := by
  have hP : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance
  unfold poleMeasure weightedGap
  rw [Measure.map_apply poleFrequency_measurable MeasurableSet.univ,preimage_univ,← univ_prod_univ,
    Measure.prod_prod,parameter_probability.measure_univ,mul_one,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply lintegral_congr_ae
  filter_upwards [hg] with y hy
  simp only [inverseDensity,max_eq_right hy]

theorem pole_measure_first_moment_top (ν : Measure ℝ) [IsFiniteMeasure ν]
    (δ : ℝ) (hd : 0<δ) (hg : ∀ᵐ y ∂ν, δ≤y) (hn : ν univ≠0) :
    (∫⁻ s, ENNReal.ofReal s ∂poleMeasure ν δ)=∞ := by
  have : IsFiniteMeasure (weightedGap ν δ) := weightedGap_finite ν δ hd
  have hP : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance
  let q : ℝ×ℝ→ENNReal := fun v=>ENNReal.ofReal (poleFrequency v)
  have hq : Measurable q := ENNReal.measurable_ofReal.comp poleFrequency_measurable
  unfold poleMeasure
  rw [lintegral_map ENNReal.measurable_ofReal poleFrequency_measurable,lintegral_prod _ hq.aemeasurable]
  change (∫⁻ y, ∫⁻ u, q (y,u) ∂parameterMeasure ∂weightedGap ν δ)=∞
  unfold weightedGap
  rw [lintegral_withDensity_eq_lintegral_mul _ (inverseDensity_measurable δ) hq.lintegral_prod_right']
  change (∫⁻ y, inverseDensity δ y*(∫⁻ u, q (y,u) ∂parameterMeasure) ∂ν)=∞
  suffices E : (∫⁻ y, inverseDensity δ y*(∫⁻ u, q (y,u) ∂parameterMeasure) ∂ν) =
      ∫⁻ _y : ℝ, (⊤:ℝ≥0∞) ∂ν by
    rw [E,lintegral_const,ENNReal.top_mul hn]
  apply lintegral_congr_ae
  filter_upwards [hg] with y hy
  have hY := hd.trans_le hy
  have hMu : Measurable (fun u : ℝ=>q (y,u)) :=
    hq.comp (measurable_const.prodMk measurable_id)
  rw [← (lintegral_const_mul (μ:=parameterMeasure) (inverseDensity δ y) hMu),
    ← SAQG.Release.MixedInverse.parameter_fraction_inv_diverges]
  apply lintegral_congr_ae
  filter_upwards [parameter_ae] with u hu
  have hF : 0<parameterFraction u := mul_pos hu.1 (sub_pos.mpr hu.2)
  simp only [inverseDensity,max_eq_right hy,q,poleFrequency,← ENNReal.ofReal_mul (inv_nonneg.2 hY.le)]
  congr 1
  field_simp [hY.ne',hF.ne']

/-- Positive-measure form of pole:both on the actual collective gap.
The new sharing angle has already been integrated in ν; the probe
Feynman parameter u here is independent of that angle. -/
theorem pole_measure_probe_lintegral (ν : Measure ℝ) [IsFiniteMeasure ν] (δ z : ℝ)
    (hd : 0<δ) (hz : 0≤z) (hg : ∀ᵐ y ∂ν, δ≤y) :
    (∫⁻ s, ENNReal.ofReal (s/(s+z)) ∂poleMeasure ν δ) =
    ∫⁻ y, ∫⁻ u, ENNReal.ofReal ((y+parameterFraction u*z)⁻¹) ∂parameterMeasure ∂ν := by
  have : IsFiniteMeasure (weightedGap ν δ) := weightedGap_finite ν δ hd
  have hP : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance
  let f : ℝ→ENNReal := fun s=>ENNReal.ofReal (s/(s+z))
  have hf : Measurable f := by unfold f; fun_prop
  let q := f ∘ poleFrequency
  have hq : Measurable q := hf.comp poleFrequency_measurable
  change (∫⁻ s, f s ∂poleMeasure ν δ) = _
  unfold poleMeasure
  rw [lintegral_map hf poleFrequency_measurable]
  change (∫⁻ p, q p ∂(weightedGap ν δ).prod parameterMeasure)=_
  rw [lintegral_prod _ hq.aemeasurable]
  unfold weightedGap
  rw [lintegral_withDensity_eq_lintegral_mul _ (inverseDensity_measurable δ) hq.lintegral_prod_right']
  apply lintegral_congr_ae
  filter_upwards [hg] with y hy
  have hY := hd.trans_le hy
  have hMu : Measurable (fun u : ℝ=>q (y,u)) :=
    hq.comp (measurable_const.prodMk measurable_id)
  change inverseDensity δ y*(∫⁻ u, q (y,u) ∂parameterMeasure)=_
  rw [← (lintegral_const_mul (μ:=parameterMeasure) (inverseDensity δ y) hMu)]
  apply lintegral_congr_ae
  filter_upwards [parameter_ae] with u hu
  have hF : 0<parameterFraction u := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hDz : 0<y+parameterFraction u*z := add_pos_of_pos_of_nonneg hY (mul_nonneg hF.le hz)
  have hz' : 0<y/parameterFraction u+z := add_pos_of_pos_of_nonneg (div_pos hY hF) hz
  simp only [inverseDensity,max_eq_right hy,q,f,Function.comp_apply,poleFrequency,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hY.le)]
  congr 1
  field_simp [hY.ne',hF.ne',hDz.ne',hz'.ne']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def actualPoleMeasure (S : SpectralPort ι) (x a b δ : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) : PositiveShearMeasure :=
  positivePoleMeasure (axialGapMeasure S x a b) δ hd (axialGapMeasure_gap S x a b δ hg)

theorem actual_pole_first_moment_top (S : SpectralPort ι) (x a b δ : ℝ)
    (ha : 0<a) (hb : 0<b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    (∫⁻ s, ENNReal.ofReal s ∂(actualPoleMeasure S x a b δ hd hg).mu)=∞ := by
  apply pole_measure_first_moment_top _ δ hd (axialGapMeasure_gap S x a b δ hg)
  rw [axialGapMeasure_mass]
  exact (ENNReal.mul_pos_iff.2 ⟨ENNReal.ofReal_pos.2 ha,ENNReal.ofReal_pos.2 hb⟩).ne'

theorem actual_pole_stationary_response (S : SpectralPort ι) (x a b δ z h : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hz : 0≤z) :
    let P := actualPoleMeasure S x a b δ hd hg
    P.action z h (transverseAt z h) = z*P.response z*h^2 :=
  optimal_action _ z h hz

#print axioms positivePoleMeasure
#print axioms pole_measure_total_mass
#print axioms actual_pole_first_moment_top
#print axioms pole_measure_probe_lintegral
#print axioms actual_pole_stationary_response
end
end SAQG.Full.Dynamics.Section16PoleMeasure
