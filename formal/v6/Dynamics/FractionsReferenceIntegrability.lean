import Dynamics.FractionsProductMidpoint
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual two-continuous-fraction reciprocal is measurable and
integrable against any finite held support law on its strictly
positive common domain. This removes an analytic input from the
literal §19 resolution estimate. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 1100000

theorem continuousTwoFractionResponse_measurable (a b : ℝ) :
    Measurable (fun w => continuousTwoFractionResponse w a b) := by
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let f := fun v : (ℝ×ℝ)×ℝ => rigidProductReciprocal v.1.1 a b v.2 v.1.2
  have hF : Measurable f := by unfold f rigidProductReciprocal; fun_prop
  have h1 := hF.stronglyMeasurable.integral_prod_right' (ν:=ν)
  have h2 := h1.integral_prod_right' (ν:=ν)
  unfold continuousTwoFractionResponse
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact h2.measurable

private theorem probability_nonnegative_bounded_mean
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ→ℝ} {B : ℝ}
    (hMeas : Measurable f) (hf : ∀ᵐ x ∂μ,0≤f x ∧ f x≤B) :
    0≤(∫ x,f x ∂μ) ∧ (∫ x,f x ∂μ)≤B := by
  have hI : Integrable f μ := Integrable.of_bound hMeas.aestronglyMeasurable B
    (hf.mono (fun _ hx => by rw [Real.norm_of_nonneg hx.1]; exact hx.2))
  refine ⟨integral_nonneg_of_ae (hf.mono (fun _ hx => hx.1)),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae hI (integrable_const B) (hf.mono (fun _ hx => hx.2))

theorem continuousTwoFractionResponse_bounded (W w a b : ℝ) (hW : 0<W) (hw : W≤w)
    (ha : 0≤a) (hb : 0≤b) :
    0≤continuousTwoFractionResponse w a b ∧ continuousTwoFractionResponse w a b≤W⁻¹ := by
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let hν : IsProbabilityMeasure ν := by
    constructor
    simp [ν,Real.volume_Ioc]
  let I := fun v => ∫ u,rigidProductReciprocal w a b u v ∂ν
  have hU : ∀ᵐ u ∂ν,u∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hI (v : ℝ) (hv : v∈Ioc (0:ℝ) 1) : 0≤I v ∧ I v≤W⁻¹ := by
    apply probability_nonnegative_bounded_mean
    · unfold rigidProductReciprocal; fun_prop
    · exact hU.mono (fun u hu => by
        have hm : W≤w+a*u+b*v := by linarith only [hw,mul_nonneg ha hu.1.le,mul_nonneg hb hv.1.le]
        have hp := hW.trans_le hm
        exact ⟨(inv_pos.mpr hp).le,(inv_le_inv₀ hp hW).2 hm⟩)
  have hMeas : Measurable I := by
    have hF : Measurable (fun z : ℝ×ℝ => rigidProductReciprocal w a b z.2 z.1) := by
      unfold rigidProductReciprocal; fun_prop
    exact (hF.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable
  unfold continuousTwoFractionResponse
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact probability_nonnegative_bounded_mean hMeas (hU.mono hI)

theorem continuousTwoFractionResponse_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (y₀ x a b : ℝ) (hw : 0<y₀+x) (ha : 0≤a) (hb : 0≤b)
    (support : ∀ᵐ y ∂μ,y₀≤y) :
    Integrable (fun y => continuousTwoFractionResponse (y+x) a b) μ := by
  have hM := (continuousTwoFractionResponse_measurable a b).comp (measurable_id.add_const x)
  apply Integrable.of_bound hM.aestronglyMeasurable (y₀+x)⁻¹
  filter_upwards [support] with y hy
  have H := continuousTwoFractionResponse_bounded (y₀+x) (y+x) a b hw (by linarith only [hy]) ha hb
  change ‖continuousTwoFractionResponse (y+x) a b‖≤(y₀+x)⁻¹
  rw [Real.norm_of_nonneg H.1]
  exact H.2

#print axioms continuousTwoFractionResponse_measurable
#print axioms continuousTwoFractionResponse_bounded
#print axioms continuousTwoFractionResponse_integrable
end
end SAQG.Full.Dynamics.Fractions
