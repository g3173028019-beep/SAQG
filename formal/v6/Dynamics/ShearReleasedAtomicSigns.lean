import Dynamics.Moments
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Basic.Complex.BigOperators

/-! §15.1: forward signs of zD and the positive simple-pole inverse
coefficient on the genuine finite positive released law. This is not
the separate full continuum released→clamped Stieltjes passage. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter Complex
open scoped Topology ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 440000

variable {ι : Type*} [Fintype ι]

def releasedFiniteD (F d : ℝ) (t w : ι→ℝ) (z : ℂ) : ℂ :=
  (d:ℂ)+1/((F:ℂ)*z)+∑ i, (w i:ℂ)/((t i:ℂ)+z)

def releasedFiniteDenominator (F d : ℝ) (t w : ι→ℝ) (z : ℂ) : ℂ :=
  (F⁻¹:ℝ)+(d:ℂ)*z+∑ i, (w i:ℂ)*(z/((t i:ℂ)+z))

theorem released_finite_compliance_factor (F d : ℝ) (t w : ι→ℝ)
    (hF : F≠0) {z : ℂ} (Z : z≠0) :
    z*releasedFiniteD F d t w z=releasedFiniteDenominator F d t w z := by
  unfold releasedFiniteD releasedFiniteDenominator
  rw [mul_add,mul_add,Finset.mul_sum]
  have E : z*(1/((F:ℂ)*z))=(F⁻¹:ℝ) := by
    push_cast
    field_simp [Z,show (F:ℂ)≠0 by exact_mod_cast hF]
  rw [E]
  have S : (∑ i, z*((w i:ℂ)/((t i:ℂ)+z)))=∑ i, (w i:ℂ)*(z/((t i:ℂ)+z)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [S]
  ring

private theorem released_fraction_imag (z : ℂ) (t : ℝ) (N : (t:ℂ)+z≠0) :
    (z/((t:ℂ)+z)).im=t*z.im/Complex.normSq ((t:ℂ)+z) := by
  have E : z/((t:ℂ)+z)=1-(t:ℂ)/((t:ℂ)+z) := by field_simp [N]; ring
  rw [E,Complex.sub_im,Complex.one_im,zero_sub,div_eq_mul_inv,Complex.mul_im,Complex.inv_im]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.add_im]
  ring

theorem released_finite_denominator_upper (F d : ℝ) (t w : ι→ℝ) (D : 0≤d)
    (T : ∀ i,0<t i) (W : ∀ i,0≤w i) (N : 0<d ∨ ∃ i,0<w i)
    (z : ℂ) (Z : 0<z.im) :
    0<(releasedFiniteDenominator F d t w z).im := by
  have A (i : ι) : (t i:ℂ)+z≠0 := by
    intro E
    have h := congrArg Complex.im E
    have nz : z.im≠0 := Z.ne'
    exact nz (by simpa using h)
  have H (i : ι) : (((w i:ℂ)*(z/((t i:ℂ)+z))).im)=w i*(t i*z.im/Complex.normSq ((t i:ℂ)+z)) := by
    rw [Complex.mul_im,released_fraction_imag z (t i) (A i)]
    simp
  have Hd : ((d:ℂ)*z).im=d*z.im := by simp [Complex.mul_im]
  unfold releasedFiniteDenominator
  simp only [Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_sum,Hd]
  simp_rw [H]
  have J (i : ι) : 0≤w i*(t i*z.im/Complex.normSq ((t i:ℂ)+z)) := by
    exact mul_nonneg (W i) (div_nonneg (mul_nonneg (T i).le Z.le) (Complex.normSq_nonneg _))
  rcases N with p | ⟨i,p⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos p Z) (Finset.sum_nonneg fun i _ => J i)
  · have k : 0<w i*(t i*z.im/Complex.normSq ((t i:ℂ)+z)) :=
      mul_pos p (div_pos (mul_pos (T i) Z) (Complex.normSq_pos.2 (A i)))
    exact add_pos_of_nonneg_of_pos (mul_nonneg D Z.le)
      (k.trans_le (Finset.single_le_sum (fun j _ => J j) (Finset.mem_univ i)))

def releasedFiniteReal (F d : ℝ) (t w : ι→ℝ) (x : ℝ) : ℝ :=
  F⁻¹+d*x+∑ i, w i*(x/(t i+x))

def releasedFiniteSlope (d : ℝ) (t w : ι→ℝ) (x : ℝ) : ℝ :=
  d+∑ i, w i*t i/(t i+x)^2

theorem released_finite_real_hasDeriv (F d : ℝ) (t w : ι→ℝ) (x : ℝ)
    (X : ∀ i,t i+x≠0) :
    HasDerivAt (releasedFiniteReal F d t w) (releasedFiniteSlope d t w x) x := by
  have J (i : ι) : HasDerivAt (fun r => w i*(r/(t i+r))) (w i*t i/(t i+x)^2) x := by
    have D := hasDerivAt_id x
    have H := (D.fun_div (D.const_add (t i)) (X i)).const_mul (w i)
    have S : w i*((1*(t i+x)-x*1)/(t i+x)^2)=w i*t i/(t i+x)^2 := by ring
    change HasDerivAt (fun r => w i*(r/(t i+r))) _ x at H
    simp only [id_eq] at H
    rwa [S] at H
  have K := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => J i)
  have L : HasDerivAt (fun r : ℝ => F⁻¹+d*r) d x := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id x).const_mul d).const_add F⁻¹
  exact L.fun_add K

theorem released_finite_real_slope_positive (d : ℝ) (t w : ι→ℝ) (D : 0≤d)
    (T : ∀ i,0<t i) (W : ∀ i,0≤w i) (N : 0<d ∨ ∃ i,0<w i)
    (x : ℝ) (X : ∀ i,t i+x≠0) : 0<releasedFiniteSlope d t w x := by
  have J (i : ι) : 0≤w i*t i/(t i+x)^2 := by positivity [W i,(T i).le]
  unfold releasedFiniteSlope
  rcases N with p | ⟨i,p⟩
  · exact add_pos_of_pos_of_nonneg p (Finset.sum_nonneg fun i _ => J i)
  · have k : 0<w i*t i/(t i+x)^2 := div_pos (mul_pos p (T i)) (sq_pos_of_ne_zero (X i))
    exact add_pos_of_nonneg_of_pos D (k.trans_le (Finset.single_le_sum (fun j _ => J j) (Finset.mem_univ i)))

theorem released_finite_inverse_positive_simple_residue
    (F d : ℝ) (t w : ι→ℝ) (D : 0≤d) (T : ∀ i,0<t i) (W : ∀ i,0≤w i)
    (N : 0<d ∨ ∃ i,0<w i) (x : ℝ) (X : ∀ i,t i+x≠0)
    (Z : releasedFiniteReal F d t w x=0) :
    0<(releasedFiniteSlope d t w x)⁻¹ ∧
      Tendsto (fun e : ℝ => e*(releasedFiniteReal F d t w (x+e))⁻¹)
        (𝓝[≠] (0:ℝ)) (𝓝 ((releasedFiniteSlope d t w x)⁻¹)) := by
  have P := released_finite_real_slope_positive d t w D T W N x X
  have J := (released_finite_real_hasDeriv F d t w x X).tendsto_slope_zero
  have E := J.inv₀ P.ne'
  have C : (fun e : ℝ => (e⁻¹ • (releasedFiniteReal F d t w (x+e)-releasedFiniteReal F d t w x))⁻¹)=
      (fun e => e*(releasedFiniteReal F d t w (x+e))⁻¹) := by
    funext e
    rw [Z,sub_zero,smul_eq_mul,mul_inv_rev,inv_inv,mul_comm]
  rw [C] at E
  exact ⟨inv_pos.2 P,E⟩

#print axioms released_finite_denominator_upper
#print axioms released_finite_inverse_positive_simple_residue
end
end SAQG.Full.Dynamics
