import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.Basic

/-! A second-order pointwise response on a bounded packet gives its actual
variance coefficient with a controlled third absolute moment. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 900000

theorem narrow_packet_mean_from_uniform_remainder {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (t : A → ℝ)
    (h₃ : Integrable (fun a => |t a|^3) μ)
    (ht : Integrable t μ) (ht₂ : Integrable (fun a => (t a)^2) μ)
    (hmean : ∫ a, t a ∂μ = 0)
    (f : A → ℝ) (hf : Integrable f μ) (F d₁ d₂ B : ℝ)
    (hP : ∀ᵐ a ∂μ, |f a-F-d₁*t a-(d₂/2)*(t a)^2|≤B*|t a|^3) :
    |(∫ a, f a ∂μ)-F-(d₂/2)*(∫ a, (t a)^2 ∂μ)|≤
      B*(∫ a, |t a|^3 ∂μ) := by
  let r := fun a => f a-F-d₁*t a-(d₂/2)*(t a)^2
  have iF : Integrable (fun _ : A => F) μ := integrable_const _
  have i₁ := ht.const_mul d₁
  have i₂ := ht₂.const_mul (d₂/2)
  have ir : Integrable r μ := ((hf.sub iF).sub i₁).sub i₂
  have R : (∫ a,r a ∂μ) = (∫ a,f a ∂μ)-F-(d₂/2)*(∫ a,(t a)^2 ∂μ) := by
    unfold r
    have h₁ := integral_sub ((hf.sub iF).sub i₁) i₂
    have h₂ := integral_sub (hf.sub iF) i₁
    have h₃ := integral_sub hf iF
    simp only [Pi.sub_apply] at h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    have hu : μ.real Set.univ = 1 := by simp [Measure.real_def]
    simp only [integral_const, hu, one_smul, integral_const_mul, hmean, mul_zero, sub_zero]
  rw [← R,← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae ir.abs (h₃.const_mul B) hP)

theorem positive_multiplication_zero_expectation {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (R : A → ℝ) (ψ : A → ℂ) (hR : ∀ᵐ a ∂μ, 0≤R a)
    (hi : Integrable (fun a => R a*‖ψ a‖^2) μ) (h₀ : (∫ a, R a*‖ψ a‖^2 ∂μ)=0) :
    ∀ᵐ a ∂μ, R a • ψ a = 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (hR.mono fun a ha => mul_nonneg ha (sq_nonneg _)) hi).mp h₀
  filter_upwards [hz] with a ha
  rcases mul_eq_zero.mp ha with h|h
  · exact h ▸ zero_smul ℝ _
  · have hψ : ψ a=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (ψ a)])
    rw [hψ,smul_zero]

#print axioms narrow_packet_mean_from_uniform_remainder
#print axioms positive_multiplication_zero_expectation
end
end SAQG.Full.Dynamics
