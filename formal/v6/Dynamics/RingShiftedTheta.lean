import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! Shifted ring theta identity for the actual Feynman fraction.
The shift remains in the winding phase. -/
noncomputable section
namespace SAQG.Full.Dynamics

private theorem gaussian_sq_summable (d : ℝ) (hd : 0 < d) :
    Summable (fun w : ℤ => Real.exp (-d*(w:ℝ)^2)) := by
  have H : Summable (fun n : ℕ => Real.exp (-d*(n:ℝ))) :=
    Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hd) (f:=fun n => (n:ℝ)) (fun _ => le_rfl)
  have P : Summable (fun n : ℕ => Real.exp (-d*(n:ℝ)^2)) := by
    apply H.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    intro n
    apply Real.exp_le_exp.mpr
    have hn : (n:ℝ) ≤ (n:ℝ)^2 := by
      cases n with
      | zero => simp
      | succ n =>
          have hp : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+1 by omega)
          nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ ((n+1:ℕ):ℝ) by positivity)]
    exact mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hd.le)
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · simpa using P
  · simpa using P

theorem ring_shifted_gaussian_theta (a s : ℝ) (ha : 0 < a) :
    (∑' n : ℤ, Real.exp (-Real.pi*a*((n:ℝ)+s)^2)) =
      (1/Real.sqrt a)*(∑' w : ℤ, Real.exp (-Real.pi/a*(w:ℝ)^2) *
        Real.cos (2*Real.pi*(w:ℝ)*s)) := by
  let b : ℂ := (-a*s : ℝ)
  let g : ℤ → ℂ := fun w =>
    (Real.exp (-Real.pi/a*(w:ℝ)^2):ℂ) *
      Complex.exp ((2*Real.pi*(w:ℝ)*s : ℝ)*Complex.I)
  have hg : Summable g := by
    apply (gaussian_sq_summable (Real.pi/a) (by positivity)).of_norm_bounded
    intro w
    simp [g,Complex.norm_exp,neg_div, ← Complex.ofReal_intCast, ← Complex.ofReal_pow]
  have hleft (n : ℤ) :
      Complex.exp (-Real.pi*(a:ℂ)*(n:ℂ)^2+2*Real.pi*b*(n:ℂ)) *
        Complex.exp (-Real.pi*(a:ℂ)*(s:ℂ)^2) =
      (Real.exp (-Real.pi*a*((n:ℝ)+s)^2):ℂ) := by
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    unfold b
    push_cast
    ring
  have hright (w : ℤ) :
      Complex.exp (-Real.pi/(a:ℂ)*((w:ℂ)+Complex.I*b)^2) *
        Complex.exp (-Real.pi*(a:ℂ)*(s:ℂ)^2) = g w := by
    rw [← Complex.exp_add]
    unfold g b
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [ha.ne']
    ring_nf
    rw [Complex.I_sq]
    ring
  have H := Complex.tsum_exp_neg_quadratic (a:=(a:ℂ)) (by simpa using ha) b
  let c : ℂ := Complex.exp (-Real.pi*(a:ℂ)*(s:ℂ)^2)
  have E : (∑' n : ℤ, Complex.exp (-Real.pi*(a:ℂ)*(n:ℂ)^2+2*Real.pi*b*(n:ℂ)) * c)
      = (1/(a:ℂ)^(1/2:ℂ)) *
        (∑' n : ℤ, Complex.exp (-Real.pi/(a:ℂ)*((n:ℂ)+Complex.I*b)^2) * c) := by
    simp only [tsum_mul_right]
    rw [H, mul_assoc]
  unfold c at E
  simp_rw [hleft,hright] at E
  have hh : (a:ℂ)^(1/2:ℂ) = (Real.sqrt a:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le]
    norm_num
  rw [hh, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_tsum] at E
  have HR := congrArg Complex.re E
  simp only [Complex.ofReal_re,Complex.re_ofReal_mul,Complex.re_tsum hg] at HR
  simpa only [g,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re] using HR

#print axioms ring_shifted_gaussian_theta
end SAQG.Full.Dynamics
