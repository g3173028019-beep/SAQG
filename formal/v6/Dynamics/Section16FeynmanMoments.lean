import Dynamics.PairSpectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The literal manuscript Feynman law, not an arbitrary probability
on an abstract interval. These moments convert a shifted reciprocal
into the source's 12 and 60 normalizations. -/
namespace SAQG.Full.Dynamics.Section16FeynmanMoments
open MeasureTheory Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 900000

private theorem polynomial_integrable (n : ℕ) :
    Integrable (fun u => u^n) parameterMeasure := by
  exact ((continuous_id.pow n).intervalIntegrable 0 1).1

theorem parameter_fraction_integrable (n : ℕ) :
    Integrable (fun u => parameterFraction u^n) parameterMeasure := by
  exact (((continuous_id.mul (continuous_const.sub continuous_id)).pow n).intervalIntegrable 0 1).1

theorem parameter_fraction_first :
    (∫ u, parameterFraction u ∂parameterMeasure)=1/6 := by
  have h : (fun u => parameterFraction u) = fun u:ℝ => u^1-u^2 := by
    funext u
    unfold parameterFraction
    ring
  rw [h,integral_sub (polynomial_integrable 1) (polynomial_integrable 2)]
  simp only [parameterMeasure,← intervalIntegral.integral_of_le zero_le_one]
  rw [integral_pow,integral_pow]
  norm_num

theorem parameter_fraction_second :
    (∫ u, parameterFraction u^2 ∂parameterMeasure)=1/30 := by
  have h : (fun u => parameterFraction u^2) = fun u:ℝ => (u^2-2*u^3)+u^4 := by
    funext u
    unfold parameterFraction
    ring
  have hi := (polynomial_integrable 2).sub ((polynomial_integrable 3).const_mul 2)
  have hA := integral_add hi (polynomial_integrable 4)
  simp only [Pi.sub_apply] at hA
  rw [h,hA,integral_sub (polynomial_integrable 2) ((polynomial_integrable 3).const_mul 2),
    integral_const_mul]
  simp only [parameterMeasure,← intervalIntegral.integral_of_le zero_le_one]
  rw [integral_pow,integral_pow,integral_pow]
  norm_num

theorem parameter_fraction_ae_bounds :
    ∀ᵐ u ∂parameterMeasure, 0≤parameterFraction u ∧ parameterFraction u≤1 := by
  filter_upwards [parameter_ae] with u hu
  have hu₀ : 0<u := hu.1
  have hu₁ : u<1 := hu.2
  dsimp only [parameterFraction]
  exact ⟨mul_nonneg hu₀.le (sub_nonneg.mpr hu₁.le),
    (mul_le_mul_of_nonneg_right hu₁.le (sub_nonneg.mpr hu₁.le)).trans
      (by rw [one_mul]; linarith)⟩

#print axioms parameter_fraction_first
#print axioms parameter_fraction_second
#print axioms parameter_fraction_ae_bounds
end
end SAQG.Full.Dynamics.Section16FeynmanMoments
