import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact Schur reduction for the two incoming rows and the outgoing
record row of the stated mass-plus-kinetic spectral pencil. This is
not a boundary-value existence or a scattering completeness theorem. -/
namespace SAQG.Release.RecordConversionSchur
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

variable {α : Type*} [MeasurableSpace α]

/-- The record coupling term after eliminating the literal diagonal row
(t+z)Y = -ητψ. The positive inverse moment is the calibrated ν/t identity. -/
theorem eliminated_record_coefficient (ν : Measure ℝ) (η τ χ z ψ : ℂ) (Y : ℝ → ℂ)
    (hY : ∀ᵐ t : ℝ ∂ν, ((t:ℂ)+z) * Y t = -(η*τ*ψ))
    (hne : ∀ᵐ t : ℝ ∂ν, (t:ℂ)+z ≠ 0)
    (hmoment : τ * (∫ t : ℝ, (t:ℂ)⁻¹ ∂ν) = 1) :
    η*τ*(∫ t, Y t ∂ν) +
      (η^2*τ^2*(∫ t : ℝ, (t:ℂ)⁻¹ ∂ν)-χ*z)*ψ =
      (η^2*τ*(1-τ*(∫ t : ℝ, ((t:ℂ)+z)⁻¹ ∂ν))-χ*z)*ψ := by
  have he : Y =ᵐ[ν] fun t => -(η*τ*ψ) * ((t:ℂ)+z)⁻¹ := by
    filter_upwards [hY,hne] with t e hn
    calc
      Y t = (((t:ℂ)+z) * Y t) * ((t:ℂ)+z)⁻¹ := by field_simp [hn] <;> ring
      _ = _ := by rw [e]
  rw [integral_congr_ae he, integral_const_mul]
  linear_combination η^2*τ*ψ * hmoment

/-- Taking the same incident overlap of the reduced solved spectral rows
produces precisely the 1+T V denominator. The pairing can be a product of
two incident L² channels; the algebra requires only the printed density. -/
theorem incident_overlap_denominator (μ : Measure α) (v G₀ G : α → ℂ)
    (m : α → ℂ) (T ψ : ℂ)
    (hψ : ψ = ∫ s, star (v s) * G s ∂μ)
    (hG : ∀ᵐ s ∂μ, G s = G₀ s - T*ψ*(v s*m s))
    (h₀ : Integrable (fun s => star (v s)*G₀ s) μ)
    (hV : Integrable (fun s => star (v s)*v s*m s) μ) :
    (1+T*(∫ s, star (v s)*v s*m s ∂μ))*ψ = ∫ s, star (v s)*G₀ s ∂μ := by
  let u := fun s => star (v s)*G₀ s
  let w := fun s => star (v s)*v s*m s
  have hw : Integrable (fun s => (T*ψ)*w s) μ := hV.const_mul _
  have he : (fun s => star (v s)*G s) =ᵐ[μ] fun s => u s-(T*ψ)*w s := by
    filter_upwards [hG] with s h
    simp only [u,w,h]
    ring
  rw [integral_congr_ae he,integral_sub h₀ hw,integral_const_mul] at hψ
  change (1+T*(∫ s, w s ∂μ))*ψ = ∫ s, u s ∂μ
  linear_combination hψ

#print axioms eliminated_record_coefficient
#print axioms incident_overlap_denominator
end
end SAQG.Release.RecordConversionSchur
