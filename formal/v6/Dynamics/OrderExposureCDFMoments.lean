import Dynamics.OrderGapResolventSeries
import Dynamics.OrderRigidBridge
import Dynamics.ComplianceSeries

/-! The exact original moving compliance inverse moments, and the
calibrated rigid inverse moments, after the genuine Feynman average.
The measured CDF is that of the original finite port. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open SAQG.Full.Dynamics.ComplianceCone
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

theorem measuredGuide_origin_floor (S : SpectralPort ι) (d : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) : d≤guideF S.dynamics 0 := by
  have h := compressedPort_bound S.dynamics 0 0 d le_rfl le_rfl hd (S.dynamics_gap d hg)
  have hp : 0<portResponse S.dynamics 0 := by simpa [compressedPort] using h.1
  have hU : portResponse S.dynamics 0 ≤ d⁻¹ := by simpa [compressedPort] using h.2
  rw [guideF_matches S.dynamics 0 le_rfl]
  simpa using inv_anti₀ hp hU

theorem measuredGuideCDF_gap (S : SpectralPort ι) (d : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) :
    ∀ᵐ y ∂(guideCDF S.dynamics d hd (S.dynamics_gap d hg)).measure, d≤y := by
  have h : ∀ᵐ y ∂(guideCDF S.dynamics d hd (S.dynamics_gap d hg)).measure,
      guideF S.dynamics 0≤y := by
    rw [ae_iff]
    simp only [not_le]
    change (guideCDF S.dynamics d hd (S.dynamics_gap d hg)).measure (Iio (guideF S.dynamics 0))=0
    exact guide_measure_open_below S.dynamics d hd (S.dynamics_gap d hg)
  exact h.mono (fun _ h' => (measuredGuide_origin_floor S d hd hg).trans h')

def actualNuCDFFixedCoefficient (S : SpectralPort ι) (d : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (c : ℝ) (n : ℕ) : ℝ :=
  averagedFeynmanPower n * (∫ y, ((c+y)^(n+1))⁻¹ ∂(guideCDF S.dynamics d hd (S.dynamics_gap d hg)).measure)

theorem actualNuCDFFixedCoefficient_series (S : SpectralPort ι) (d : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (c z : ℝ) (hc : 0≤c) (hz : z∈Ico (0:ℝ) d) :
    HasSum (fun n => (-z)^n*actualNuCDFFixedCoefficient S d hd hg c n)
      (literalComplianceRadial S.dynamics c z) := by
  let ν := (guideCDF S.dynamics d hd (S.dynamics_gap d hg)).measure
  letI : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics d hd (S.dynamics_gap d hg)⟩
  have hf : ∀ᵐ y ∂ν, d≤c+y :=
    (measuredGuideCDF_gap S d hd hg).mono (fun _ h => by linarith)
  have hz' : |z|<d := by rw [abs_of_nonneg hz.1]; exact hz.2
  have H := separated_gapped_resolvent_series ν (fun y => c+y) d z (by fun_prop) hd hf hz'
  have hE : literalComplianceRadial S.dynamics c z =
      ∫ u, ∫ y, (c+y+parameterFraction u*z)⁻¹ ∂ν ∂parameterMeasure := by
    rw [literalComplianceRadial_stieltjes S.dynamics d c z hd (S.dynamics_gap d hg) hc hz.1]
    apply integral_congr_ae
    filter_upwards with u
    apply integral_congr_ae
    filter_upwards with y
    ring_nf
  rw [hE]
  exact H

def actualNuCDFExposureCoefficient (S : SpectralPort ι) (d : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (x a b : ℝ) (n : ℕ) : ℝ :=
  averagedFeynmanPower n * (∫ y, moment (exposureMeasure a b) (fun q : ℝ×ℝ => q.1+q.2) (x+y) (n+1)
    ∂(guideCDF S.dynamics d hd (S.dynamics_gap d hg)).measure)

def actualRigidExposureCoefficient (a b r : ℝ) (n : ℕ) : ℝ :=
  averagedFeynmanPower n * moment (exposureMeasure a b) (fun q : ℝ×ℝ => q.1+q.2) r (n+1)

private theorem inverse_power_floor_integrable {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (s : E→ℝ) (hs : Measurable s)
    (d : ℝ) (hd : 0<d) (hfloor : ∀ᵐ y ∂μ, d≤s y) (n : ℕ) :
    Integrable (fun y => ((s y)^(n+1))⁻¹) μ := by
  refine (integrable_const ((d^(n+1))⁻¹)).mono' (by fun_prop) ?_
  filter_upwards [hfloor] with y hy
  have h := hd.trans_le hy
  rw [Real.norm_of_nonneg (by positivity : 0≤((s y)^(n+1))⁻¹)]
  exact inv_anti₀ (pow_pos hd _) (pow_le_pow_left₀ hd.le hy _)

/-- Fubini for every true coefficient, on the same original rectangle. -/
theorem actualNuCDFExposureCoefficient_eq_integral (S : SpectralPort ι) (d : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (x a b : ℝ) (hx : 0≤x) (n : ℕ) :
    (∫ q, actualNuCDFFixedCoefficient S d hd hg (x+q.1+q.2) n ∂exposureMeasure a b) =
      actualNuCDFExposureCoefficient S d hd hg x a b n := by
  let μ := exposureMeasure a b
  let ν := (guideCDF S.dynamics d hd (S.dynamics_gap d hg)).measure
  letI : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  letI : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics d hd (S.dynamics_gap d hg)⟩
  let s := fun q : (ℝ×ℝ)×ℝ => x+q.1.1+q.1.2+q.2
  have hs : Measurable s := by unfold s; fun_prop
  have hAE : ∀ᵐ q ∂(μ.prod ν), d≤s q := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hs)).2 ?_
    filter_upwards [exposure_support_inner a b] with q hq
    filter_upwards [measuredGuideCDF_gap S d hd hg] with y hy
    unfold s
    linarith [hq.1.1,hq.2.1]
  have hI := inverse_power_floor_integrable (μ.prod ν) s hs d hd hAE n
  unfold actualNuCDFExposureCoefficient actualNuCDFFixedCoefficient
  rw [integral_const_mul]
  congr 1
  change (∫ q, ∫ y, (s (q,y)^(n+1))⁻¹ ∂ν ∂μ) = _
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  filter_upwards with y
  unfold moment s
  apply integral_congr_ae
  filter_upwards with q
  congr 2
  ring

theorem actualNuCDFFixedCoefficient_integrable (S : SpectralPort ι) (d : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (x a b : ℝ) (hx : 0≤x) (n : ℕ) :
    Integrable (fun q : ℝ×ℝ => actualNuCDFFixedCoefficient S d hd hg (x+q.1+q.2) n) (exposureMeasure a b) := by
  let μ := exposureMeasure a b
  let ν := (guideCDF S.dynamics d hd (S.dynamics_gap d hg)).measure
  letI : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  letI : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics d hd (S.dynamics_gap d hg)⟩
  let s := fun q : (ℝ×ℝ)×ℝ => x+q.1.1+q.1.2+q.2
  have hs : Measurable s := by unfold s; fun_prop
  have hAE : ∀ᵐ q ∂(μ.prod ν), d≤s q := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hs)).2 ?_
    filter_upwards [exposure_support_inner a b] with q hq
    filter_upwards [measuredGuideCDF_gap S d hd hg] with y hy
    unfold s
    linarith [hq.1.1,hq.2.1]
  exact (inverse_power_floor_integrable (μ.prod ν) s hs d hd hAE n).integral_prod_left.const_mul _

theorem actualNuCDFFixedCoefficient_uniform (S : SpectralPort ι) (d : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (c : ℝ) (hc : 0≤c) (n : ℕ) :
    0≤actualNuCDFFixedCoefficient S d hd hg c n ∧
    actualNuCDFFixedCoefficient S d hd hg c n≤d⁻¹/d^n := by
  let ν := (guideCDF S.dynamics d hd (S.dynamics_gap d hg)).measure
  letI : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics d hd (S.dynamics_gap d hg)⟩
  have hf : ∀ᵐ y ∂ν, d≤c+y :=
    (measuredGuideCDF_gap S d hd hg).mono (fun _ h => by linarith)
  let w := fun y => (((c+y)^(n+1)))⁻¹
  have hI := inverse_power_floor_integrable ν (fun y => c+y) (by fun_prop) d hd hf n
  have h₀ : 0≤∫ y, w y ∂ν := integral_nonneg_of_ae
    (hf.mono fun y h => inv_nonneg.2 (pow_nonneg (hd.le.trans h) _))
  have h₁ : (∫ y, w y ∂ν)≤(d^(n+1))⁻¹ := by
    have H := integral_mono_ae hI (integrable_const ((d^(n+1))⁻¹))
      (hf.mono fun y h => inv_anti₀ (pow_pos hd _) (pow_le_pow_left₀ hd.le h _))
    simpa using H
  have hW : averagedFeynmanPower n≤1 := by
    have hm : Measurable (fun u => (parameterFraction u)^n) := by unfold parameterFraction; fun_prop
    have hA : ∀ᵐ u ∂parameterMeasure, 0≤(parameterFraction u)^n ∧ (parameterFraction u)^n≤1 := by
      filter_upwards [parameterFraction_ae_bounds] with u hu
      exact ⟨pow_nonneg hu.1 _,by simpa using pow_le_pow_left₀ hu.1 hu.2 n⟩
    have hi : Integrable (fun u => (parameterFraction u)^n) parameterMeasure :=
      (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
        (hA.mono fun _ h=>by rw [Real.norm_of_nonneg h.1]; exact h.2)
    simpa [averagedFeynmanPower] using
      integral_mono_ae hi (integrable_const (1:ℝ)) (hA.mono fun _ h => h.2)
  change 0≤averagedFeynmanPower n*(∫ y, w y ∂ν) ∧ _
  refine ⟨mul_nonneg (averagedFeynmanPower_pos n).le h₀,?_⟩
  have H := mul_le_mul hW h₁ h₀ zero_le_one
  change averagedFeynmanPower n*(∫ y,w y ∂ν)≤_
  convert H using 1
  rw [pow_succ]
  field_simp
  <;> ring

theorem actualRigidExposureCoefficient_series (a b r d z : ℝ)
    (hd : 0<d) (hr : d≤r) (hz : |z|<d) :
    HasSum (fun n=> (-z)^n*actualRigidExposureCoefficient a b r n)
      (∫ u, rectangleCompliance a b (r+shiftedPairMoment z u) ∂feynmanExposure) := by
  let μ := exposureMeasure a b
  letI : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hf : ∀ᵐ q : ℝ×ℝ ∂μ, d≤r+q.1+q.2 := by
    filter_upwards [exposure_support_inner a b] with q hq
    linarith [hq.1.1,hq.2.1]
  have H := separated_gapped_resolvent_series μ (fun q : ℝ×ℝ => r+q.1+q.2) d z (by fun_prop) hd hf hz
  have hC (n : ℕ) : (∫ q : ℝ×ℝ, ((r+q.1+q.2)^(n+1))⁻¹ ∂μ) =
      moment μ (fun q : ℝ×ℝ => q.1+q.2) r (n+1) := by
    unfold moment
    apply integral_congr_ae
    filter_upwards with q
    congr 2
    ring
  have hE : (∫ u, rectangleCompliance a b (r+shiftedPairMoment z u) ∂feynmanExposure) =
      ∫ u, ∫ q : ℝ×ℝ, (r+q.1+q.2+parameterFraction u*z)⁻¹ ∂μ ∂parameterMeasure := by
    change (∫ u, rectangleCompliance a b (r+shiftedPairMoment z u) ∂parameterMeasure) = _
    apply integral_congr_ae
    filter_upwards with u
    unfold rectangleCompliance moment shiftedPairMoment parameterFraction
    simp only [pow_one]
    apply integral_congr_ae
    filter_upwards with q
    ring_nf
  rw [hE]
  simp_rw [hC] at H
  exact H

theorem actualNuRigidExposureCoefficient_strict (S : SpectralPort ι) (M x a b d : ℝ)
    (hM : 0<M) (hx : 0<x) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ i, d≤S.mass i^2) (hs : baseVisibleSpread S) :
    ∃! r : ℝ, x+guideF S.dynamics 0<r ∧
      rectangleCompliance a b r=8*Real.pi*guideWorkJ S.dynamics x a b ∧
      ∀ n : ℕ, n≠0 → actualRigidExposureCoefficient a b r n <
        actualNuCDFExposureCoefficient S d hd hg x a b n := by
  have hg' := S.dynamics_gap d hg
  have hs' := measuredSpread_implies_visible_levels S hs
  obtain ⟨r,⟨hr,hR,hO⟩,_⟩ :=
    actual_measured_all_rightmost_inverse_moments S.dynamics M x a b d hx ha hb hM hd hg' hs'
  obtain ⟨r₀,_,hU⟩ := real_measured_unique_rigid_control S.dynamics x a b d hx ha hb hd hg' hs'
  refine ⟨r,⟨hr,hR,?_⟩,fun s hs₀ => (hU s ⟨hs₀.1,hs₀.2.1⟩).trans (hU r ⟨hr,hR⟩).symm⟩
  intro n hn
  cases n with
  | zero => exact (hn rfl).elim
  | succ j =>
    have H := hO j
    exact mul_lt_mul_of_pos_left H (averagedFeynmanPower_pos _)

#print axioms actualNuCDFFixedCoefficient_series
#print axioms actualNuCDFExposureCoefficient_eq_integral
#print axioms actualRigidExposureCoefficient_series
#print axioms actualNuRigidExposureCoefficient_strict
end SAQG.Full.Dynamics
