import Dynamics.MovingShearUVResidualBounds
import Dynamics.MovingShearUVActualPair
import Dynamics.MovingShearUVMeasuredDifference
import Dynamics.MovingShearNuFirstMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual §30 occupied-pair and compliance log-cutoff residuals
vanish after averaging on the same load measures as the signed spectrum.
The unbounded compliance side uses its true first absolute moment,
without a second-moment or bounded-support hypothesis. -/
namespace SAQG.Full.Dynamics.MovingShearUVResidualAverage

open SAQG.Quantum SAQG.Release.MeasuredTimelike
open MovingShearUVPrimitive MovingShearUVResidual MovingShearUVResidualBounds
open MovingShearUVActualPair MovingShearUVMeasuredDifference MovingShearNuBase MovingShearNuFirstMean
open MeasureTheory Filter Set
open scoped Topology

noncomputable section
set_option maxHeartbeats 950000

def pairLogResidual (R : ℝ) (q : ResolvedPair) : ℝ :=
  pairResidual (Real.sqrt q.1.1) (Real.sqrt q.1.2) R

def complianceLogResidual (R y : ℝ) : ℝ :=
  pairResidual (Real.sqrt y) (Real.sqrt y) R

private theorem residual_comp_measurable {α : Type*} [MeasurableSpace α]
    {m n : α→ℝ} (hm : Measurable m) (hn : Measurable n) (R : ℝ) :
    Measurable (fun z => pairResidual (m z) (n z) R) := by
  have ht : MeasurableSet {z | (m z+n z)^2 < R} :=
    measurableSet_lt ((hm.add hn).pow_const 2) measurable_const
  have ha : Measurable (fun z => Real.arcosh ((R-(m z^2+n z^2))/(2*m z*n z))) := by
    unfold Real.arcosh
    fun_prop
  have hb : Measurable (fun z => pairNormalizedCutoff (m z) (n z) R) :=
    ha.ite ht measurable_const
  exact (hb.sub measurable_const).add (hm.mul hn).log

theorem pairLogResidual_measurable (R : ℝ) : Measurable (pairLogResidual R) :=
  residual_comp_measurable
    (Real.continuous_sqrt.measurable.comp (measurable_fst.comp measurable_fst))
    (Real.continuous_sqrt.measurable.comp (measurable_snd.comp measurable_fst)) R

theorem complianceLogResidual_measurable (R : ℝ) : Measurable (complianceLogResidual R) :=
  residual_comp_measurable Real.continuous_sqrt.measurable Real.continuous_sqrt.measurable R

variable {ι : Type*} [Fintype ι]

/-- The actual pushforward through both rectangular loads preserves
integrability of the first absolute moment of the compliance gaps. -/
theorem original_compliance_gaps_first_absolute_moment (S : SpectralPort ι)
    (x a b δ : ℝ) (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    Integrable (fun y : ℝ => y) (originalComplianceGaps S x a b δ hd hg) := by
  let ν := actualNu S δ hd hg
  let E := exposureMeasure a b
  let _ : IsFiniteMeasure E := by unfold E exposureMeasure; infer_instance
  let _ : IsProbabilityMeasure ν :=
    ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  let f := fun q : ℝ×ℝ => x+q.1+q.2
  let B := x+max a 0+max b 0
  have hf : Measurable f := by unfold f; fun_prop
  have hB : Integrable f E := by
    refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
    filter_upwards [exposure_support_inner a b] with q hq
    have h0 : 0≤f q := by unfold f; linarith [hq.1.1,hq.2.1]
    rw [Real.norm_of_nonneg h0]
    unfold f B
    linarith [hq.1.2,hq.2.2,le_max_left a 0,le_max_left b 0]
  have hν : Integrable (fun y : ℝ => y) ν := (original_measured_nu_first_mean S δ hd hg).1
  have H := (hν.comp_snd E).add (hB.comp_fst ν)
  change Integrable (fun y : ℝ => y) (Measure.map (exposureGap x) (E.prod ν))
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    (exposureGap_measurable x).aemeasurable).2 H

private theorem compliance_residual_domination (S : SpectralPort ι) (x a b δ R : ℝ)
    (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hR : 1≤R) :
    ∀ᵐ y ∂originalComplianceGaps S x a b δ hd hg,
      ‖complianceLogResidual R y‖ ≤ Real.log 4+|Real.log δ|+y := by
  filter_upwards [original_compliance_gaps_delta S x a b δ hx hd hg] with y hy
  rw [Real.norm_eq_abs]
  exact original_compliance_residual_first_moment_dominates δ y R hd hy hR

private theorem compliance_residual_majorant_integrable (S : SpectralPort ι)
    (x a b δ : ℝ) (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    Integrable (fun y => Real.log 4+|Real.log δ|+y)
      (originalComplianceGaps S x a b δ hd hg) := by
  let _ := originalComplianceGaps_finite S x a b δ hd hg
  exact (integrable_const (Real.log 4+|Real.log δ|)).add
    (original_compliance_gaps_first_absolute_moment S x a b δ hx hd hg)

theorem original_compliance_log_residual_integrable (S : SpectralPort ι) (x a b δ R : ℝ)
    (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hR : 1≤R) :
    Integrable (complianceLogResidual R) (originalComplianceGaps S x a b δ hd hg) :=
  (compliance_residual_majorant_integrable S x a b δ hx hd hg).mono'
    (complianceLogResidual_measurable R).aestronglyMeasurable
    (compliance_residual_domination S x a b δ R hx hd hg hR)

theorem original_compliance_log_residual_average_tendsto (S : SpectralPort ι)
    (x a b δ : ℝ) (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    Tendsto (fun R : ℝ => ∫ y, complianceLogResidual R y ∂originalComplianceGaps S x a b δ hd hg)
      atTop (𝓝 0) := by
  have hp : ∀ᵐ y ∂originalComplianceGaps S x a b δ hd hg,
      Tendsto (fun R : ℝ => complianceLogResidual R y) atTop (𝓝 ((fun _ : ℝ=> (0:ℝ)) y)) := by
    filter_upwards [original_compliance_gaps_delta S x a b δ hx hd hg] with y hy
    exact original_cutoff_log_residual_tendsto (Real.sqrt y) (Real.sqrt y)
      (Real.sqrt_pos.mpr (hd.trans_le hy)) (Real.sqrt_pos.mpr (hd.trans_le hy))
  have h := tendsto_integral_filter_of_dominated_convergence (fun y => Real.log 4+|Real.log δ|+y)
    (.of_forall fun R => (complianceLogResidual_measurable R).aestronglyMeasurable)
    ((eventually_ge_atTop (1:ℝ)).mono fun R hR => compliance_residual_domination S x a b δ R hx hd hg hR)
    (compliance_residual_majorant_integrable S x a b δ hx hd hg) hp
  simpa only [integral_zero] using h

variable [DecidableEq ι]

def pairResidualCap (S : SpectralPort ι) (x a b : ℝ) : ℝ :=
  max 0 (SAQG.Release.MixedKernelLog.ceilingMass S (max 0 (x+a+b)))

private theorem pair_residual_domination (S : SpectralPort ι) (x a b δ R : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (hR : max 1 (8*pairResidualCap S x a b)≤R) :
    ∀ᵐ q ∂actualSamples S x a b,
      ‖pairLogResidual R q‖≤2*pairResidualCap S x a b+2*(2*pairResidualCap S x a b)^2 := by
  let B := pairResidualCap S x a b
  have hB : 0≤B := le_max_left _ _
  have hR1 : 1≤R := (le_max_left _ _).trans hR
  have hR0 : 0<R := zero_lt_one.trans_le hR1
  have hR8 : 8*B≤R := (le_max_right _ _).trans hR
  filter_upwards [original_pair_sampler_mass_square_box S x a b δ hg] with q hq
  let m := Real.sqrt q.1.1
  let n := Real.sqrt q.1.2
  have hm : 0<m := Real.sqrt_pos.mpr (hd.trans_le hq.1.1)
  have hn : 0<n := Real.sqrt_pos.mpr (hd.trans_le hq.2.1)
  have hmSq : m^2≤B := by
    unfold m B pairResidualCap
    rw [Real.sq_sqrt (hd.le.trans hq.1.1)]
    exact hq.1.2.trans (le_max_right _ _)
  have hnSq : n^2≤B := by
    unfold n B pairResidualCap
    rw [Real.sq_sqrt (hd.le.trans hq.2.1)]
    exact hq.2.2.trans (le_max_right _ _)
  let D := m^2+n^2
  have hD : 0≤D := by unfold D; positivity
  have hDB : D≤2*B := by unfold D; linarith
  have hDR : 4*(m^2+n^2)≤R := by unfold D at hDB; linarith
  have hD1 : D/R≤D := (div_le_iff₀ hR0).mpr (by
    nlinarith only [mul_nonneg hD (sub_nonneg.mpr hR1)])
  have hRSq : 1≤R^2 := by nlinarith only [hR1,sq_nonneg (R-1)]
  have hD2 : 2*D^2/R^2≤2*D^2 := (div_le_iff₀ (sq_pos_of_pos hR0)).mpr (by
    nlinarith only [mul_nonneg (show 0≤2*D^2 by positivity) (sub_nonneg.mpr hRSq)])
  have hD3 : D^2≤(2*B)^2 := pow_le_pow_left₀ hD hDB 2
  change ‖pairResidual m n R‖≤2*B+2*(2*B)^2
  rw [Real.norm_eq_abs]
  have h := original_pair_cutoff_residual_abs_bound m n R hm hn hDR
  change |pairResidual m n R|≤D/R+2*D^2/R^2 at h
  linarith only [h,hD1,hD2,hD3,hDB]

theorem original_pair_log_residual_integrable (S : SpectralPort ι) (x a b δ R : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (hR : max 1 (8*pairResidualCap S x a b)≤R) :
    Integrable (pairLogResidual R) (actualSamples S x a b) :=
  (integrable_const (2*pairResidualCap S x a b+2*(2*pairResidualCap S x a b)^2)).mono'
    (pairLogResidual_measurable R).aestronglyMeasurable
    (pair_residual_domination S x a b δ R hd hg hR)

theorem original_pair_log_residual_average_tendsto (S : SpectralPort ι) (x a b δ : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    Tendsto (fun R : ℝ => ∫ q, pairLogResidual R q ∂actualSamples S x a b)
      atTop (𝓝 0) := by
  have hp : ∀ᵐ q ∂actualSamples S x a b,
      Tendsto (fun R : ℝ => pairLogResidual R q) atTop (𝓝 ((fun _ : ResolvedPair=> (0:ℝ)) q)) := by
    filter_upwards [original_pair_sampler_mass_square_box S x a b δ hg] with q hq
    exact original_cutoff_log_residual_tendsto (Real.sqrt q.1.1) (Real.sqrt q.1.2)
      (Real.sqrt_pos.mpr (hd.trans_le hq.1.1)) (Real.sqrt_pos.mpr (hd.trans_le hq.2.1))
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ResolvedPair=> 2*pairResidualCap S x a b+2*(2*pairResidualCap S x a b)^2)
    (.of_forall fun R => (pairLogResidual_measurable R).aestronglyMeasurable)
    ((eventually_ge_atTop (max 1 (8*pairResidualCap S x a b))).mono
      fun R hR => pair_residual_domination S x a b δ R hd hg hR)
    (integrable_const _) hp
  simpa only [integral_zero] using h

theorem original_average_uv_log_residual_difference_tendsto (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    Tendsto (fun R : ℝ =>
      (∫ q, pairLogResidual R q ∂actualSamples S x a b) -
      (∫ y, complianceLogResidual R y ∂originalComplianceGaps S x a b δ hd hg)) atTop (𝓝 0) := by
  simpa only [sub_self] using
    (original_pair_log_residual_average_tendsto S x a b δ hd hg).sub
      (original_compliance_log_residual_average_tendsto S x a b δ hx hd hg)

#print axioms pairLogResidual_measurable
#print axioms complianceLogResidual_measurable
#print axioms original_compliance_gaps_first_absolute_moment
#print axioms original_compliance_log_residual_integrable
#print axioms original_compliance_log_residual_average_tendsto
#print axioms original_pair_log_residual_integrable
#print axioms original_pair_log_residual_average_tendsto
#print axioms original_average_uv_log_residual_difference_tendsto
end
end SAQG.Full.Dynamics.MovingShearUVResidualAverage
