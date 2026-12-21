import Dynamics.OrderCommonMeasure
import Dynamics.OrderMiddleMoments
import Dynamics.OrderNuLiteral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The literal original pair and compliance probes are Laplace
transforms of their two effective times against one checked
positive common measure. A finite exponential moment makes
the effective-time powers their actual convergent Taylor
coefficients. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal Nat
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

def measuredResolvedEffectiveTime (r : MeasuredClockPair) : ℝ :=
  max 0 (harmonicProperTime r.2.1 r.2.2)

def measuredComplianceEffectiveTime (r : MeasuredClockPair) : ℝ :=
  max 0 (harmonicProperTime (r.1.2*(1-r.1.1)) (r.1.2*r.1.1))

private theorem measuredResolvedEffectiveTime_measurable : Measurable measuredResolvedEffectiveTime := by
  unfold measuredResolvedEffectiveTime harmonicProperTime
  fun_prop

private theorem measuredComplianceEffectiveTime_measurable : Measurable measuredComplianceEffectiveTime := by
  unfold measuredComplianceEffectiveTime harmonicProperTime
  fun_prop

/-- The chart pair/radial damping and power probes are instances of
the same measured pushforward: at almost every physical time,
the harmless nonnegative extension of the phase equals the source
harmonic proper time. -/
theorem common_lintegral_harmonic_chart (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c : ℝ) (K : ℝ → ℝ≥0∞) (hK : Measurable K) (resolved : Bool) :
    let τ := if resolved then measuredResolvedEffectiveTime else measuredComplianceEffectiveTime
    (∫⁻ r, K (τ r) ∂measuredCommonMeasure S hr hs c) =
      ∫⁻ u, ∫⁻ T, measuredTimeWeight S c T *
        actualTwoLegExpectation S hr hs (T*(1-u)) (T*u)
          (fun q => ENNReal.ofReal ((q.1+q.2)⁻¹)*K
            (if resolved then harmonicProperTime q.1 q.2 else harmonicProperTime (T*(1-u)) (T*u)))
        ∂ringTime ∂parameterMeasure := by
  intro τ
  have hτ : Measurable τ := by
    cases resolved
    · exact measuredComplianceEffectiveTime_measurable
    · exact measuredResolvedEffectiveTime_measurable
  have hKτ : Measurable (fun r => K (τ r)) := hK.comp hτ
  rw [measuredCommon_lintegral S hr hs c (fun r => K (τ r)) hKτ]
  apply lintegral_congr_ae
  filter_upwards [parameter_ae] with u hu
  apply lintegral_congr_ae
  filter_upwards [ringTime_ae] with T hT
  have h₁ : 0 < T*(1-u) := mul_pos hT (sub_pos.2 hu.2)
  have h₂ : 0 < T*u := mul_pos hT hu.1
  congr 1
  unfold actualTwoLegExpectation
  apply lintegral_congr_ae
  filter_upwards [actualMeasuredTime_order_support S hr hs (T*(1-u)) (T*u)] with q hq
  have h₃ := h₁.trans_le hq.1
  have h₄ := h₂.trans_le hq.2
  cases resolved
  · simp only [τ,Bool.false_eq_true,if_false,measuredComplianceEffectiveTime,
      max_eq_right (harmonicProperTime_pos _ _ h₁ h₂).le]
  · simp only [τ,if_true,measuredResolvedEffectiveTime,max_eq_right (harmonicProperTime_pos _ _ h₃ h₄).le]

theorem common_laplace_pair_eq (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c z : ℝ) :
    (∫⁻ r, ENNReal.ofReal (Real.exp (-z*measuredResolvedEffectiveTime r)) ∂measuredCommonMeasure S hr hs c) =
      measuredPairChart S hr hs c z := by
  let K := fun h : ℝ => ENNReal.ofReal (Real.exp (-z*h))
  have hK : Measurable K := by unfold K; fun_prop
  have H := common_lintegral_harmonic_chart S hr hs c K hK true
  simp only [if_true] at H
  change (∫⁻ r, K (measuredResolvedEffectiveTime r) ∂measuredCommonMeasure S hr hs c) = _
  rw [H]
  unfold measuredPairChart K
  apply lintegral_congr_ae
  filter_upwards [parameter_ae] with u hu
  apply lintegral_congr_ae
  filter_upwards [ringTime_ae] with T hT
  congr 1
  unfold actualTwoLegExpectation
  apply lintegral_congr_ae
  filter_upwards [actualMeasuredTime_order_support S hr hs (T*(1-u)) (T*u)] with q hq
  have h₁ := (mul_pos hT (sub_pos.2 hu.2)).trans_le hq.1
  have h₂ := (mul_pos hT hu.1).trans_le hq.2
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (add_pos h₁ h₂).le)]
  unfold resolvedPairDamping
  rw [div_eq_mul_inv,mul_comm]

theorem common_laplace_nu_eq (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c z : ℝ) :
    (∫⁻ r, ENNReal.ofReal (Real.exp (-z*measuredComplianceEffectiveTime r)) ∂measuredCommonMeasure S hr hs c) =
      measuredNuChart S hr hs c z := by
  let K := fun h : ℝ => ENNReal.ofReal (Real.exp (-z*h))
  have hK : Measurable K := by unfold K; fun_prop
  have H := common_lintegral_harmonic_chart S hr hs c K hK false
  simp only [Bool.false_eq_true,if_false] at H
  change (∫⁻ r, K (measuredComplianceEffectiveTime r) ∂measuredCommonMeasure S hr hs c) = _
  rw [H]
  unfold measuredNuChart K
  apply lintegral_congr_ae
  filter_upwards [parameter_ae] with u hu
  apply lintegral_congr_ae
  filter_upwards [ringTime_ae] with T hT
  congr 1
  unfold actualTwoLegExpectation
  apply lintegral_congr_ae
  filter_upwards [actualMeasuredTime_order_support S hr hs (T*(1-u)) (T*u)] with q hq
  have h₁ := (mul_pos hT (sub_pos.2 hu.2)).trans_le hq.1
  have h₂ := (mul_pos hT hu.1).trans_le hq.2
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (add_pos h₁ h₂).le)]
  unfold compliancePairDamping
  rw [div_eq_mul_inv,mul_comm]

theorem common_effective_higher_moments_order (S : SpectralPort ι)
    (hr : (schurGuideR S).PosDef) (hs : baseVisibleSpread S) (c : ℝ) (n : ℕ)
    (hc : 0 ≤ c) (hn : n ≠ 0) :
    let μ := measuredCommonMeasure S hr hs c
    (∫⁻ r, ENNReal.ofReal ((measuredComplianceEffectiveTime r)^n) ∂μ) <
      ∫⁻ r, ENNReal.ofReal ((measuredResolvedEffectiveTime r)^n) ∂μ ∧
      (∫⁻ r, ENNReal.ofReal ((measuredResolvedEffectiveTime r)^n) ∂μ) < ∞ := by
  intro μ
  let K := fun h : ℝ => ENNReal.ofReal (h^n)
  have hK : Measurable K := by unfold K; fun_prop
  have h₁ := common_lintegral_harmonic_chart S hr hs c K hK false
  have h₂ := common_lintegral_harmonic_chart S hr hs c K hK true
  simp only [if_true] at h₂
  simp only [Bool.false_eq_true,if_false] at h₁
  have he₁ : (∫⁻ r, K (measuredComplianceEffectiveTime r) ∂μ) =
      ∫⁻ r, measuredNuMomentDensity S hr hs c n r ∂(parameterMeasure.prod ringTime) := by
    rw [show μ=measuredCommonMeasure S hr hs c from rfl,h₁,
      lintegral_prod _ (measuredNuMomentDensity_measurable S hr hs c n).aemeasurable]
    unfold measuredNuMomentDensity
    apply lintegral_congr_ae
    filter_upwards [parameter_ae] with u hu
    apply lintegral_congr_ae
    filter_upwards [ringTime_ae] with T hT
    congr 1
    unfold actualTwoLegExpectation
    apply lintegral_congr_ae
    filter_upwards [actualMeasuredTime_order_support S hr hs (T*(1-u)) (T*u)] with q hq
    have h₁ := (mul_pos hT (sub_pos.2 hu.2)).trans_le hq.1
    have h₂ := (mul_pos hT hu.1).trans_le hq.2
    unfold K measuredComplianceMomentKernel
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (add_pos h₁ h₂).le),div_eq_mul_inv,mul_comm]
  have he₂ : (∫⁻ r, K (measuredResolvedEffectiveTime r) ∂μ) =
      ∫⁻ r, measuredPairMomentDensity S hr hs c n r ∂(parameterMeasure.prod ringTime) := by
    rw [show μ=measuredCommonMeasure S hr hs c from rfl,h₂,
      lintegral_prod _ (measuredPairMomentDensity_measurable S hr hs c n).aemeasurable]
    unfold measuredPairMomentDensity
    apply lintegral_congr_ae
    filter_upwards [parameter_ae] with u hu
    apply lintegral_congr_ae
    filter_upwards [ringTime_ae] with T hT
    congr 1
    unfold actualTwoLegExpectation
    apply lintegral_congr_ae
    filter_upwards [actualMeasuredTime_order_support S hr hs (T*(1-u)) (T*u)] with q hq
    have h₁ := (mul_pos hT (sub_pos.2 hu.2)).trans_le hq.1
    have h₂ := (mul_pos hT hu.1).trans_le hq.2
    unfold K measuredResolvedMomentKernel
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (add_pos h₁ h₂).le),div_eq_mul_inv,mul_comm]
  change (∫⁻ r, K (measuredComplianceEffectiveTime r) ∂μ) <
    (∫⁻ r, K (measuredResolvedEffectiveTime r) ∂μ) ∧
    (∫⁻ r, K (measuredResolvedEffectiveTime r) ∂μ) < ∞
  simp only [he₁,he₂]
  exact actualMeasuredChart_higherMomentOrder S hr hs c n hc hn

#print axioms common_laplace_pair_eq
#print axioms common_laplace_nu_eq
#print axioms common_effective_higher_moments_order
end SAQG.Full.Dynamics
