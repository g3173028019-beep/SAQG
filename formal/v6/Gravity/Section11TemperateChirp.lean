import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The fixed-metric tempered-weight inverse problem in §11.1:
exact Schwartz-discourse multiplication, actual chirps (not formal
Gaussian integrals) and non-assumed reference Fourier identity. -/
open MeasureTheory Filter Set Complex
open scoped FourierTransform Topology SchwartzMap TemperedDistribution
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

def contactChirp (a x : ℝ) : ℂ :=
  Complex.exp (((a*x^2:ℝ):ℂ)*Complex.I)

theorem contact_chirp_temperate (a : ℝ) : (contactChirp a).HasTemperateGrowth := by
  have Q : (fun x : ℝ => a*x^2).HasTemperateGrowth := by fun_prop
  have C₁ := Real.hasTemperateGrowth_cos.comp Q
  have C₂ := Real.hasTemperateGrowth_sin.comp Q
  have R : contactChirp a = fun x => (Real.cos (a*x^2):ℂ) +
      (Real.sin (a*x^2):ℂ)*Complex.I := by
    funext x
    unfold contactChirp
    rw [Complex.exp_ofReal_mul_I]
  rw [R]
  fun_prop

def contactChirpDistribution (a : ℝ) : 𝓢'(ℝ,ℂ) :=
  (contact_chirp_temperate a).toTemperedDistribution volume

def contactCoefficient (a ε : ℝ) : ℂ := (ε:ℂ)+(a:ℂ)*Complex.I
def contactDamped (a ε x : ℝ) : ℂ := Complex.exp (-contactCoefficient a ε * (x:ℂ)^2)
def contactDampedKernel (a ε k : ℝ) : ℂ :=
  ((Real.pi:ℂ)/contactCoefficient a ε)^(1/2:ℂ) *
    Complex.exp (-((2*Real.pi*k:ℝ):ℂ)^2/(4*contactCoefficient a ε))

theorem original_real_drive_gaussian_damped_fourier (a ε : ℝ) (hε : 0<ε) :
    𝓕 (contactDamped a ε) = contactDampedKernel a ε := by
  funext k
  rw [Real.fourier_real_eq_integral_exp_smul]
  have B : 0 < (contactCoefficient a ε).re := by simp [contactCoefficient,hε]
  have E : (fun x : ℝ => Complex.exp ((↑(-2*Real.pi*x*k):ℂ)*Complex.I) • contactDamped a ε x) =
      (fun x : ℝ => Complex.exp (Complex.I * (-((2*Real.pi*k:ℝ):ℂ)) * x) *
        Complex.exp (-contactCoefficient a ε * (x:ℂ)^2)) := by
    funext x
    rw [smul_eq_mul,contactDamped]
    congr 2
    push_cast
    ring
  rw [E, fourierIntegral_gaussian B,contactDampedKernel,neg_sq]

theorem actual_contact_damped_integrable (a ε : ℝ) (hε : 0<ε) :
    Integrable (contactDamped a ε) := by
  have B : 0 < (contactCoefficient a ε).re := by simp [contactCoefficient,hε]
  unfold contactDamped
  simpa only [zero_mul, add_zero] using
    integrable_cexp_quadratic B (0:ℂ) (0:ℂ)

private theorem coefficient_zero_im_nonzero (a : ℝ) (ha : 0<a) :
    (contactCoefficient a 0).im ≠ 0 := by simpa [contactCoefficient] using ha.ne'

private theorem coefficient_zero_nonzero (a : ℝ) (ha : 0<a) :
    contactCoefficient a 0 ≠ 0 := by
  intro E
  exact coefficient_zero_im_nonzero a ha (by rw [E,zero_im])

theorem actual_contact_damped_kernel_closed_cont (a k : ℝ) (ha : 0<a) :
    ContinuousAt (fun ε => contactDampedKernel a ε k) 0 := by
  let c := contactCoefficient a
  have cC : ContinuousAt c 0 := Complex.continuous_ofReal.continuousAt.add continuousAt_const
  have N := coefficient_zero_nonzero a ha
  have D : (Real.pi:ℂ)/c 0∈Complex.slitPlane := by
    right
    rw [Complex.div_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,zero_div,zero_sub]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero (coefficient_zero_im_nonzero a ha))
      (Complex.normSq_pos.mpr N).ne')
  have p : ContinuousAt (fun z : ℂ => z^(1/2:ℂ)) ((Real.pi:ℂ)/c 0) :=
    continuousAt_cpow_const D
  have pC := p.comp' (f:=fun ε : ℝ => (Real.pi:ℂ)/c ε) (continuousAt_const.div cC N)
  have eC : ContinuousAt (fun ε : ℝ =>
      -((2*Real.pi*k:ℝ):ℂ)^2/(4*c ε)) 0 :=
    continuousAt_const.div (continuousAt_const.mul cC) (mul_ne_zero (by norm_num) N)
  exact pC.mul (Complex.continuous_exp.continuousAt.comp' (f:=fun ε : ℝ =>
    -((2*Real.pi*k:ℝ):ℂ)^2/(4*c ε)) eC)

def contactFourierConstant (a : ℝ) : ℂ := ((Real.pi:ℂ)/contactCoefficient a 0)^(1/2:ℂ)

theorem contact_fourier_constant_nonzero (a : ℝ) (ha : 0<a) : contactFourierConstant a ≠ 0 :=
  (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2
    (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (coefficient_zero_nonzero a ha))

theorem original_chirp_fourier_closed_shape (a k : ℝ) (ha : 0<a) :
    contactDampedKernel a 0 k = contactFourierConstant a * contactChirp (Real.pi^2/a) k := by
  unfold contactDampedKernel contactFourierConstant contactChirp
  congr 2
  have A : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  simp only [contactCoefficient,ofReal_zero,zero_add]
  push_cast
  field_simp [Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem actual_contact_damped_point_bound (a ε x : ℝ) (hε : 0≤ε) :
    ‖contactDamped a ε x‖ ≤ 1 := by
  rw [contactDamped,Complex.norm_exp,← Real.exp_zero,Real.exp_le_exp]
  have E : ((-contactCoefficient a ε * (x:ℂ)^2)).re = -(ε*x^2) := by
    have D : (contactCoefficient a ε).re=ε := by simp [contactCoefficient]
    rw [← Complex.ofReal_pow,Complex.mul_re,Complex.neg_re,D,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,neg_mul]
  rw [E]
  exact neg_nonpos.mpr (mul_nonneg hε (sq_nonneg _))

theorem actual_contact_damped_kernel_uniform_bound (a ε x : ℝ) (ha : 0<a) (hε : 0≤ε) :
    ‖contactDampedKernel a ε x‖ ≤ (Real.pi/a)^(1/2:ℝ) := by
  let c := contactCoefficient a ε
  have C₁ : c.re=ε := by simp [c,contactCoefficient]
  have C₂ : c.im=a := by simp [c,contactCoefficient]
  have ca : a≤‖c‖ := by rw [← C₂]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have ex : ‖Complex.exp (-((2*Real.pi*x:ℝ):ℂ)^2/(4*c))‖ ≤ 1 := by
    rw [Complex.norm_exp,← Real.exp_zero,Real.exp_le_exp,
      ← Complex.ofReal_pow, ← Complex.ofReal_neg,Complex.div_re]
    have Ee : (4*c).re=4*ε := by rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num]; simp [C₁]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero,Ee]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      (Complex.normSq_nonneg _)
  rw [contactDampedKernel,norm_mul]
  have B : ‖((Real.pi:ℂ)/c)^(1/2:ℂ)‖ ≤ (Real.pi/a)^(1/2:ℝ) := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.norm_cpow_real,norm_div,Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left Real.pi_pos.le ha ca) (by norm_num)
  exact (mul_le_mul_of_nonneg_left ex (norm_nonneg _)).trans (by simpa only [mul_one] using B)

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.contact_chirp_temperate
#print axioms SAQG.Sections.Gravity.Section11.original_real_drive_gaussian_damped_fourier
#print axioms SAQG.Sections.Gravity.Section11.actual_contact_damped_kernel_closed_cont
#print axioms SAQG.Sections.Gravity.Section11.original_chirp_fourier_closed_shape
#print axioms SAQG.Sections.Gravity.Section11.actual_contact_damped_point_bound
#print axioms SAQG.Sections.Gravity.Section11.actual_contact_damped_kernel_uniform_bound
