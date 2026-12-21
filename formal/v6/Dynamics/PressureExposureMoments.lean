import Dynamics.ComplianceMatchedSpectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Actual normalized two-coordinate exposure moments for the second
unfitted-order line/phase comparison in §25. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace SAQG.Full.Dynamics.PressureLineMoments
open SAQG.Full.Dynamics.ComplianceCone

private theorem unitFraction_pow_integrable (n : ℕ) :
    Integrable (fun t : ℝ => t^n) feynmanExposure := by
  have h : ∀ᵐ t ∂feynmanExposure, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  refine (integrable_const (1:ℝ)).mono'
    (show Measurable (fun t : ℝ => t^n) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [h] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.1.le _)]
  simpa using pow_le_pow_left₀ ht.1.le ht.2 n

theorem exact_unitFraction_pow (n : ℕ) :
    (∫ t, t^n ∂feynmanExposure) = (n+1:ℝ)⁻¹ := by
  unfold feynmanExposure
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_pow]
  have hN : n+1 ≠ 0 := by omega
  simp [hN,one_div]

def normalizedRectExposure : Measure (ℝ×ℝ) := feynmanExposure.prod feynmanExposure

def shiftReadout (a b : ℝ) (q : ℝ×ℝ) := a*q.1+b*q.2

theorem normalized_shift_first (a b : ℝ) :
    (∫ q, shiftReadout a b q ∂normalizedRectExposure) = (a+b)/2 := by
  have h₁ : Integrable (fun t : ℝ => t) feynmanExposure := by
    simpa using unitFraction_pow_integrable 1
  have iL := ((h₁.const_mul a).mul_prod (integrable_const (1:ℝ) (μ:=feynmanExposure)))
  have iR := ((integrable_const (1:ℝ) (μ:=feynmanExposure)).mul_prod (h₁.const_mul b))
  simp only [mul_one,one_mul] at iL iR
  unfold shiftReadout normalizedRectExposure
  rw [integral_add iL iR]
  have e (a : ℝ) :
      (∫ q : ℝ×ℝ, a*q.1 ∂feynmanExposure.prod feynmanExposure) = a/2 := by
    have H := integral_prod_mul (μ:=feynmanExposure) (ν:=feynmanExposure)
      (fun t => a*t) (fun _ => (1:ℝ))
    simp only [mul_one,integral_const,measureReal_def,measure_univ,
      ENNReal.toReal_one,one_smul] at H
    have M : (∫ t : ℝ, t ∂feynmanExposure) = (2:ℝ)⁻¹ := by
      have H1 := exact_unitFraction_pow 1
      norm_num [pow_one] at H1 ⊢
      exact H1
    rw [H,integral_const_mul,M]
    ring
  have e' :
      (∫ q : ℝ×ℝ, b*q.2 ∂feynmanExposure.prod feynmanExposure) = b/2 := by
    have H := integral_prod_mul (μ:=feynmanExposure) (ν:=feynmanExposure)
      (fun _ => (1:ℝ)) (fun t => b*t)
    simp only [one_mul,integral_const,measureReal_def,measure_univ,
      ENNReal.toReal_one,one_smul] at H
    have M : (∫ t : ℝ, t ∂feynmanExposure) = (2:ℝ)⁻¹ := by
      have H1 := exact_unitFraction_pow 1
      norm_num [pow_one] at H1 ⊢
      exact H1
    rw [H,integral_const_mul,M]
    ring
  rw [e a,e']
  ring

theorem normalized_shift_second (a b : ℝ) :
    (∫ q, (shiftReadout a b q)^2 ∂normalizedRectExposure) =
      (a^2+b^2)/3+a*b/2 := by
  have h₁ : Integrable (fun t : ℝ => t) feynmanExposure := by
    simpa using unitFraction_pow_integrable 1
  have h₂ : Integrable (fun t : ℝ => t^2) feynmanExposure := unitFraction_pow_integrable 2
  have iL := ((h₂.const_mul (a^2)).mul_prod (integrable_const (1:ℝ) (μ:=feynmanExposure)))
  have iR := ((integrable_const (1:ℝ) (μ:=feynmanExposure)).mul_prod (h₂.const_mul (b^2)))
  have iM := ((h₁.const_mul (2*a*b)).mul_prod h₁)
  simp only [mul_one,one_mul] at iL iR
  unfold shiftReadout normalizedRectExposure
  have hf : (fun q : ℝ×ℝ => (a*q.1+b*q.2)^2) =
      (fun q => a^2*q.1^2+(2*a*b*q.1)*q.2+b^2*q.2^2) := by funext q; ring
  rw [hf]
  have Ha := integral_add (iL.add iM) iR
  have Hb := integral_add iL iM
  simp only [Pi.add_apply] at Ha Hb
  rw [Ha,Hb]
  have eL := integral_prod_mul (μ:=feynmanExposure) (ν:=feynmanExposure)
    (fun t => a^2*t^2) (fun _ => (1:ℝ))
  have eR := integral_prod_mul (μ:=feynmanExposure) (ν:=feynmanExposure)
    (fun _ => (1:ℝ)) (fun t => b^2*t^2)
  have eM := integral_prod_mul (μ:=feynmanExposure) (ν:=feynmanExposure)
    (fun t => 2*a*b*t) (fun t => t)
  simp only [mul_one,one_mul,integral_const_mul,integral_const,measureReal_def,measure_univ,
    ENNReal.toReal_one,one_smul] at eL eR eM
  have M : (∫ t : ℝ, t ∂feynmanExposure) = (2:ℝ)⁻¹ := by
    have H1 := exact_unitFraction_pow 1
    norm_num [pow_one] at H1 ⊢
    exact H1
  have Q : (∫ t : ℝ, t^2 ∂feynmanExposure) = (3:ℝ)⁻¹ := by
    have H1 := exact_unitFraction_pow 2
    norm_num at H1 ⊢
    exact H1
  have eM' : (∫ q : ℝ×ℝ, (2*a*b*q.1)*q.2 ∂feynmanExposure.prod feynmanExposure) =
      (2*a*b*(∫ t : ℝ, t ∂feynmanExposure))*(∫ t : ℝ, t ∂feynmanExposure) :=
    eM.trans (congrArg (fun y => y*(∫ t : ℝ, t ∂feynmanExposure))
      (integral_const_mul (2*a*b) (fun t : ℝ => t)))
  simp only [integral_const_mul]
  rw [eL,eM',eR,M,Q]
  ring

#print axioms normalized_shift_first
#print axioms normalized_shift_second
end SAQG.Full.Dynamics.PressureLineMoments
