import Dynamics.MovingShearWatsonPhase
import Dynamics.MovingShearWatsonTail
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Set Filter Topology Asymptotics
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace SAQG.Full.Dynamics.Section30.Watson

theorem gamma_five_halves :
    Real.Gamma (5/2) = (3/2)*(1/2)*Real.sqrt Real.pi := by
  have gr (r : ℝ) (hr : r ≠ 0) := Real.Gamma_add_one hr
  rw [show (5/2:ℝ)=3/2+1 by norm_num,gr (3/2) (by norm_num),
    show (3/2:ℝ)=1/2+1 by norm_num,gr (1/2) (by norm_num),Real.Gamma_one_half_eq]
  ring

theorem gamma_seven_halves :
    Real.Gamma (7/2) = (5/2)*(3/2)*(1/2)*Real.sqrt Real.pi := by
  rw [show (7/2:ℝ)=5/2+1 by norm_num,Real.Gamma_add_one (by norm_num),gamma_five_halves]
  ring

theorem frequency_shift_phase (T ω x : ℝ) :
    phase T ω * phase T x = phase T (ω+x) := by
  unfold phase
  rw [← Complex.exp_add,Complex.ofReal_add,mul_add]

theorem real_sine_from_complex_halfline (T ω : ℝ) (A : ℝ → ℝ)
    (hA : IntegrableOn (fun x => (A x:ℂ)*phase T x) (Ioi 0)) :
    (phase T ω * oscillatoryHalfline T 0 (fun x=> (A x:ℂ))).im =
      ∫ x in Ioi (0:ℝ), A x*Real.sin ((ω+x)*T) := by
  unfold oscillatoryHalfline
  rw [← integral_const_mul]
  have hh : ((∫ x in Ioi (0:ℝ), phase T ω * ((A x:ℂ)*phase T x)):ℂ).im =
      ∫ x in Ioi (0:ℝ), (phase T ω*((A x:ℂ)*phase T x)).im :=
    (integral_im (hA.const_mul (phase T ω))).symm
  rw [hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change (phase T ω * ((A x:ℂ)*phase T x)).im = A x*Real.sin ((ω+x)*T)
  rw [show phase T ω * ((A x:ℂ)*phase T x) = (A x:ℂ)*phase T (ω+x) by
    rw [← frequency_shift_phase]; ring]
  have harg : carrier T * ((ω+x:ℝ):ℂ) = (((ω+x)*T:ℝ):ℂ)*Complex.I := by
    unfold carrier; push_cast; ring
  have he (y : ℝ) : Complex.exp ((y:ℂ)*Complex.I) =
      (Real.cos y:ℂ)+(Real.sin y:ℂ)*Complex.I := by
    rw [Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  unfold phase
  rw [harg,he]
  simp only [Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,zero_add,add_zero,mul_one]

theorem real_imag_preserves_oscillatory_error (ω : ℝ) {F : ℝ → ℂ} {R : ℝ → ℝ}
    (h : F =O[atTop] R) :
    (fun T => (phase T ω*F T).im) =O[atTop] R := by
  obtain ⟨C,hC⟩ := h.bound
  refine IsBigO.of_bound C (hC.mono ?_)
  intro T hT
  calc
    _ ≤ ‖phase T ω * F T‖ := Complex.abs_im_le_norm _
    _ = ‖F T‖ := by rw [norm_mul,phase_norm,one_mul]
    _ ≤ _ := hT

#print axioms gamma_five_halves
#print axioms gamma_seven_halves
#print axioms real_sine_from_complex_halfline
#print axioms real_imag_preserves_oscillatory_error
end SAQG.Full.Dynamics.Section30.Watson
