import Release.MetricContinuum
import Mathlib.MeasureTheory.Integral.Prod

/-! Physical time uses the retarded sine Green function of the massive
wave oscillator, not the auxiliary exponential parameter of a
Stieltjes resolvent. For q=|p|² and Re σ>0 its Laplace argument is
z=q+σ²; σ=ε−iω gives the manuscript's retarded z. -/
namespace SAQG.Release.Section33
open Set Filter MeasureTheory Complex
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev positiveTime : Measure ℝ := volume.restrict (Ioi 0)

def oscillator (r t : ℝ) : ℂ := ((Real.sin (r*t)/r : ℝ) : ℂ)

def timeDamping (σ : ℂ) (t : ℝ) : ℂ := Complex.exp (-σ*(t:ℂ))

theorem oscillator_norm_bound {r : ℝ} (R : 0<r) (t : ℝ) :
    ‖oscillator r t‖ ≤ r⁻¹ := by
  unfold oscillator
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos R,inv_eq_one_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) R.le

theorem original_oscillator_retarded_laplace (r : ℝ) (R : 0<r)
    (σ : ℂ) (S : 0<σ.re) :
    (∫ t : ℝ, timeDamping σ t*oscillator r t ∂positiveTime)=
      (σ^2+(r:ℂ)^2)⁻¹ := by
  let a : ℂ := -σ-(r:ℂ)*I
  let b : ℂ := -σ+(r:ℂ)*I
  let c : ℂ := I/(2*(r:ℂ))
  have A : a.re<0 := by simpa [a,Complex.mul_re] using neg_lt_zero.mpr S
  have B : b.re<0 := by simpa [b,Complex.mul_re] using neg_lt_zero.mpr S
  have A₀ : a≠0 := by intro h; simp [h] at A
  have B₀ : b≠0 := by intro h; simp [h] at B
  have R₀ : (r:ℂ)≠0 := by exact_mod_cast R.ne'
  have read (t : ℝ) : timeDamping σ t*oscillator r t=
      (Complex.exp (a*t)-Complex.exp (b*t))*c := by
    unfold timeDamping oscillator
    rw [Complex.ofReal_div,Complex.ofReal_sin,Complex.ofReal_mul,Complex.sin]
    calc
      _ = (Complex.exp (-σ*(t:ℂ))*Complex.exp (-((r:ℂ)*(t:ℂ))*I)-
          Complex.exp (-σ*(t:ℂ))*Complex.exp ((r:ℂ)*(t:ℂ)*I))*c := by
        unfold c
        ring
      _ = _ := by
        have A' : -σ*(t:ℂ)+(-((r:ℂ)*(t:ℂ))*I)=a*t := by dsimp [a]; ring
        have B' : -σ*(t:ℂ)+(r:ℂ)*(t:ℂ)*I=b*t := by dsimp [b]; ring
        rw [← Complex.exp_add,← Complex.exp_add,A',B']
  simp_rw [read]
  rw [integral_mul_const,integral_sub (integrableOn_exp_mul_complex_Ioi A 0)
    (integrableOn_exp_mul_complex_Ioi B 0)]
  change ((∫ t : ℝ in Ioi 0,Complex.exp (a*t))-
      (∫ t : ℝ in Ioi 0,Complex.exp (b*t)))*c=_
  rw [integral_exp_mul_complex_Ioi A,integral_exp_mul_complex_Ioi B]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  have AB : a*b=σ^2+(r:ℂ)^2 := by
    unfold a b
    calc
      _ = σ^2-(r:ℂ)^2*I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [← AB]
  have W : (-1/a - -1/b)=(a-b)/(a*b) := by
    field_simp [A₀,B₀]
    ring
  have H : (a-b)*c=1 := by
    have J : a-b=-2*(r:ℂ)*I := by dsimp [a,b]; ring
    rw [J]
    calc
      _ = ((-2*(r:ℂ))*(I*I))/(2*(r:ℂ)) := by unfold c; ring
      _ = 1 := by rw [← pow_two,Complex.I_sq]; field_simp [R₀]
  rw [W,div_mul_eq_mul_div,H,one_div]

theorem original_retarded_frequency_sign (q ω ε : ℝ) :
    (q:ℂ)+((ε:ℂ)-I*(ω:ℂ))^2=(q:ℂ)-((ω:ℂ)+I*(ε:ℂ))^2 := by
  linear_combination (((ε:ℂ)^2+(ω:ℂ)^2)) * Complex.I_sq

#print axioms oscillator_norm_bound
#print axioms original_oscillator_retarded_laplace
#print axioms original_retarded_frequency_sign
end
end SAQG.Release.Section33
