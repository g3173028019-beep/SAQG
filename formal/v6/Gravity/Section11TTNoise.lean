import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! §11.2 resolved normalized transverse-traceless mode: its actual
Gaussian ground preparation and physical noise/weak null response.
The stable single-mode Hamiltonian and null metric equation are the
stated premises of the original test. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
noncomputable section

def ttModeKinetic (F : ℝ) (μ : Measure ℝ) (eNormSq : ℝ → ℝ) (qDot : ℝ) : ℝ :=
  F/4 * ∫ x, qDot^2*eNormSq x ∂μ

theorem original_normalized_TT_mode_kinetic (F : ℝ) (μ : Measure ℝ)
    (eNormSq : ℝ → ℝ) (qDot : ℝ) (N : ∫ x, eNormSq x ∂μ = 2) :
    ttModeKinetic F μ eNormSq qDot=F*qDot^2/2 := by
  rw [ttModeKinetic,integral_const_mul,N]
  ring

def ttVarianceParam (ħ F ω : ℝ) : ℝ≥0 := Real.toNNReal (ħ/(2*F*ω))
def ttGroundWave (ħ F ω x : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (2*Real.pi*(ttVarianceParam ħ F ω : ℝ)))⁻¹) *
    Real.exp (-F*ω*x^2/(2*ħ))
def ttGroundMeasure (ħ F ω : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (ttGroundWave ħ F ω x ^ 2))

theorem original_TT_ground_measure_is_actual_gaussian
    (ħ F ω : ℝ) (hħ : 0<ħ) (hF : 0<F) (hω : 0<ω) :
    ttGroundMeasure ħ F ω = gaussianReal 0 (ttVarianceParam ħ F ω) := by
  have V : (ttVarianceParam ħ F ω : ℝ)=ħ/(2*F*ω) := Real.coe_toNNReal _ (by positivity)
  have vpos : 0< (ttVarianceParam ħ F ω : ℝ) := by rw [V]; positivity
  have vne : ttVarianceParam ħ F ω≠0 := fun z => vpos.ne' (by rw [z]; rfl)
  rw [ttGroundMeasure,gaussianReal_of_var_ne_zero _ vne]
  congr 1
  funext x
  rw [gaussianPDF_def, ttGroundWave, mul_pow,
    Real.sq_sqrt (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← Real.exp_natCast_mul]
  congr 2
  norm_num only [Nat.cast_ofNat, sub_zero]
  rw [V]
  field_simp

def ttHamiltonian (ħ F ω : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(ħ^2/(2*F))*deriv (deriv ψ) x+(F*ω^2/2)*x^2*ψ x

theorem original_TT_gaussian_lowest_mode_equation
    (ħ F ω : ℝ) (hħ : 0<ħ) (hF : 0<F) (x : ℝ) :
    ttHamiltonian ħ F ω (ttGroundWave ħ F ω) x =
      (ħ*ω/2)*ttGroundWave ħ F ω x := by
  let a := F*ω/ħ
  let S := Real.sqrt ((Real.sqrt (2*Real.pi*(ttVarianceParam ħ F ω : ℝ)))⁻¹)
  have P (y : ℝ) : HasDerivAt (fun t : ℝ => -F*ω*t^2/(2*ħ)) (-a*y) y := by
    refine ((((hasDerivAt_id y).pow 2).const_mul (-F*ω)).div_const (2*ħ)).congr_deriv ?_
    simp only [id_eq]
    unfold a
    field_simp
    ring
  have H (y : ℝ) : HasDerivAt (ttGroundWave ħ F ω) (-a*y*ttGroundWave ħ F ω y) y := by
    refine (P y).exp.const_mul S |>.congr_deriv ?_
    unfold ttGroundWave S
    ring
  have W : deriv (ttGroundWave ħ F ω) = fun y => -a*y*ttGroundWave ħ F ω y :=
    funext fun y => (H y).deriv
  have X := ((hasDerivAt_id x).const_mul (-a)).mul (H x)
  have R := X.deriv
  change deriv (fun y => -a*y*ttGroundWave ħ F ω y) x = _ at R
  rw [ttHamiltonian,W,R]
  simp only [id_eq]
  unfold a
  field_simp
  ring

def ttMeasuredNoise (ħ F ω : ℝ) : ℝ := ∫ x, x^2 ∂ttGroundMeasure ħ F ω

theorem original_TT_measured_noise (ħ F ω : ℝ) (hħ : 0<ħ) (hF : 0<F) (hω : 0<ω) :
    ttMeasuredNoise ħ F ω=ħ/(2*F*ω) := by
  have H := variance_fun_id_gaussianReal (μ:=0) (v:=ttVarianceParam ħ F ω)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at H
  rw [ttMeasuredNoise,original_TT_ground_measure_is_actual_gaussian ħ F ω hħ hF hω]
  have V : (ttVarianceParam ħ F ω : ℝ)=ħ/(2*F*ω) :=
    Real.coe_toNNReal _ (by positivity)
  simpa only [sub_zero,V] using H

/-- Actual null projection of the same metric equation and the independent
unit source slope. The null metric term is removed explicitly. -/
theorem original_TT_noise_and_independent_null_response (ħ F ω s : ℝ)
    (hħ : 0<ħ) (hF : 0<F) (hω : 0<ω)
    (R Sg N T : ℝ → ℝ) (metricNull : ∀ x, N x=0)
    (eqn : ∀ x, F*(R x-Sg x * N x/2)=T x/2) (T' : HasDerivAt T 1 s) :
    ω/ħ*ttMeasuredNoise ħ F ω=1/(2*F) ∧ HasDerivAt R (1/(2*F)) s := by
  constructor
  · rw [original_TT_measured_noise ħ F ω hħ hF hω]
    field_simp
  · have E : R = fun x => (1/(2*F))*T x := by
      funext x
      have H := eqn x
      rw [metricNull x,mul_zero,zero_div,sub_zero] at H
      field_simp at *
      linarith
    rw [E]
    simpa using T'.const_mul (1/(2*F))

theorem original_TT_absolute_endpoint_noise (ħ a F ω : ℝ)
    (hħ : 0<ħ) (hF : 0<F) (hω : 0<ω) (cal : 4*a*F=ħ) :
    ω*ttMeasuredNoise ħ F ω=2*a := by
  rw [original_TT_measured_noise ħ F ω hħ hF hω,← cal]
  field_simp
  ring

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.original_normalized_TT_mode_kinetic
#print axioms SAQG.Sections.Gravity.Section11.original_TT_ground_measure_is_actual_gaussian
#print axioms SAQG.Sections.Gravity.Section11.original_TT_gaussian_lowest_mode_equation
#print axioms SAQG.Sections.Gravity.Section11.original_TT_measured_noise
#print axioms SAQG.Sections.Gravity.Section11.original_TT_noise_and_independent_null_response
#print axioms SAQG.Sections.Gravity.Section11.original_TT_absolute_endpoint_noise
