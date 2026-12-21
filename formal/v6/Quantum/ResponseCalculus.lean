import Quantum.Response
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace SAQG.Quantum

variable {ι : Type*} [Fintype ι]

noncomputable def SpectralPort.moment (s : SpectralPort ι) (n : ℕ) (l : ℝ) : ℝ :=
  ∑ i, s.w i*((l+s.mass i^2)⁻¹)^n

/-- Reciprocal Stieltjes function, using exactly the positive weights
computed from the finite supported mass. Its restriction to λ ≥ 0
is 1/T, by exact_positive_decomposition. -/
noncomputable def SpectralPort.f (s : SpectralPort ι) (l : ℝ) : ℝ :=
  (s.moment 1 l)⁻¹

theorem SpectralPort.moment_one (s : SpectralPort ι) (l : ℝ) (hl : 0 ≤ l) :
    s.moment 1 l = s.T l := by
  rw [s.exact_positive_decomposition l hl]
  simp only [SpectralPort.moment,pow_one,div_eq_mul_inv]

theorem SpectralPort.moment_pos (s : SpectralPort ι) (n : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    0 < s.moment n l := by
  classical
  apply Finset.sum_pos'
  · intro i _
    have hp : 0 < l+s.mass i^2 := by have := s.positive i; positivity
    exact mul_nonneg (s.w_nonneg i) (by positivity)
  · by_contra! hz
    have hw : ∀ i, s.w i = 0 := by
      intro i
      have hp : 0 < l+s.mass i^2 := by have := s.positive i; positivity
      have h := hz i (Finset.mem_univ _)
      have hn : 0 < (l+s.mass i^2)⁻¹ ^ n := by positivity
      exact le_antisymm (nonpos_of_mul_nonpos_left h hn) (s.w_nonneg i)
    simpa [hw] using s.w_unit

theorem SpectralPort.moment_deriv (s : SpectralPort ι) (n : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    HasDerivAt (s.moment n) (-(n:ℝ)*s.moment (n+1) l) l := by
  have hm (i : ι) : 0 < l+s.mass i^2 := by have := s.positive i; positivity
  have hi (i : ι) : HasDerivAt (fun t : ℝ => (t+s.mass i^2)⁻¹)
      (-(l+s.mass i^2)⁻¹ ^ 2) l := by
    convert ((hasDerivAt_id l).add_const (s.mass i^2)).inv (hm i).ne' using 1
    <;> simp [Pi.inv_def, id_eq, div_eq_mul_inv, inv_pow]
  have hp (i : ι) : HasDerivAt (fun t : ℝ => s.w i*((t+s.mass i^2)⁻¹)^n)
      (-(n:ℝ)*(s.w i*((l+s.mass i^2)⁻¹)^(n+1))) l := by
    cases n with
    | zero => simpa using hasDerivAt_const l (s.w i)
    | succ n =>
      convert ((hi i).pow (n+1)).const_mul (s.w i) using 1
      simp [pow_succ, Nat.cast_succ]
      ring
  rw [SpectralPort.moment, Finset.mul_sum]
  convert (HasDerivAt.sum (u := Finset.univ) (fun i _ => hp i)) using 1
  funext t
  simp [SpectralPort.moment]

theorem SpectralPort.f_deriv (s : SpectralPort ι) (l : ℝ) (hl : 0 ≤ l) :
    HasDerivAt s.f (s.moment 2 l/(s.moment 1 l)^2) l := by
  unfold SpectralPort.f
  convert (s.moment_deriv 1 l hl).inv (s.moment_pos 1 l hl).ne' using 1
  simp

noncomputable def SpectralPort.slope (s : SpectralPort ι) (l : ℝ) : ℝ :=
  s.moment 2 l/(s.moment 1 l)^2

theorem SpectralPort.slope_deriv (s : SpectralPort ι) (l : ℝ) (hl : 0 ≤ l) :
    HasDerivAt s.slope (2*((s.moment 2 l)^2-s.moment 1 l*s.moment 3 l)/(s.moment 1 l)^3) l := by
  unfold SpectralPort.slope
  have hm := s.moment_pos 1 l hl
  convert (s.moment_deriv 2 l hl).div ((s.moment_deriv 1 l hl).pow 2)
      (pow_ne_zero _ hm.ne') using 1
  norm_num
  field_simp [hm.ne']
  ring

/-- Weighted Cauchy–Schwarz with 0⁰ interpreted as the usual zeroth
moment. No full-support assumption on e is required. -/
theorem SpectralPort.moment_logconvex (s : SpectralPort ι) (n : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    (s.moment (n+1) l)^2 ≤ s.moment n l*s.moment (n+2) l := by
  have h i : 0 ≤ ((l+s.mass i^2)⁻¹) := by positivity
  have sqf i : (Real.sqrt (s.w i*((l+s.mass i^2)⁻¹)^n))^2 =
      s.w i*((l+s.mass i^2)⁻¹)^n :=
    Real.sq_sqrt (mul_nonneg (s.w_nonneg i) (pow_nonneg (h i) _))
  let f := fun i => Real.sqrt (s.w i*((l+s.mass i^2)⁻¹)^n)
  let g := fun i => f i*(l+s.mass i^2)⁻¹
  have hfg i : f i*g i = s.w i*((l+s.mass i^2)⁻¹)^(n+1) := by
    change f i*(f i*(l+s.mass i^2)⁻¹) = _
    rw [← mul_assoc, ← sq, sqf i, pow_succ ((l+s.mass i^2)⁻¹) n, mul_assoc]
  have hgg i : g i^2 = s.w i*((l+s.mass i^2)⁻¹)^(n+2) := by
    change (f i*(l+s.mass i^2)⁻¹)^2 = _
    rw [mul_pow, sqf i, pow_add, mul_assoc]
  have hff (i : ι) : f i^2 = _ := sqf i
  simpa only [hff,hfg,hgg,SpectralPort.moment] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)

theorem SpectralPort.slope_ge_one (s : SpectralPort ι) (l : ℝ) (hl : 0 ≤ l) :
    1 ≤ s.slope l := by
  have h := s.moment_logconvex 0 l hl
  have h0 : s.moment 0 l = 1 := by simpa [SpectralPort.moment] using s.w_unit
  unfold SpectralPort.slope
  apply (le_div_iff₀ (by positivity [s.moment_pos 1 l hl])).2
  simpa [h0] using h

theorem SpectralPort.slope_nonincreasing_local (s : SpectralPort ι) (l : ℝ) (hl : 0 ≤ l) :
    deriv s.slope l ≤ 0 := by
  rw [(s.slope_deriv l hl).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (s.moment_logconvex 1 l hl)))
    (by positivity [s.moment_pos 1 l hl])

theorem SpectralPort.T_zero (s : SpectralPort ι) :
    s.T 0 = (∑ i, s.p i/s.mass i)^2 := by
  simp only [SpectralPort.T, SpectralPort.alpha, zero_add, zero_mul, add_zero]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  field_simp [(s.positive i).ne']

noncomputable def mixedRatio (T x a b : ℝ) : ℝ :=
  ((1+(x+a)*T)*(1+(x+b)*T))/((1+x*T)*(1+(x+a+b)*T))

theorem mixedRatio_identity (T x a b : ℝ) (hT : 0 ≤ T)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mixedRatio T x a b = 1+a*b*T^2/((1+x*T)*(1+(x+a+b)*T)) := by
  have h1 : 0 < 1+x*T := by positivity
  have h2 : 0 < 1+(x+a+b)*T := by positivity
  unfold mixedRatio
  field_simp [h1.ne', h2.ne']
  ring

theorem mixedLog_pos (T x a b : ℝ) (hT : 0 < T)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) :
    0 < Real.log (mixedRatio T x a b) := by
  apply Real.log_pos
  rw [mixedRatio_identity T x a b hT.le hx ha.le hb.le]
  have : 0 < a*b*T^2/((1+x*T)*(1+(x+a+b)*T)) := by positivity
  linarith

/-- Monotonicity at the pointwise kernel level used by the matched Schur
and absolute-response comparisons, for both n=2 and n=3. -/
theorem inverse_gap_kernel_decreases (f g c : ℝ) (n : ℕ)
    (hn : n ≠ 0) (h0 : 0 < f+c) (h : f < g) :
    (g+c)⁻¹ ^ n < (f+c)⁻¹ ^ n := by
  apply pow_lt_pow_left₀
  · exact (inv_lt_inv₀ (by linarith) h0).2 (by linarith)
  · apply inv_nonneg.mpr
    linarith
  · exact hn

theorem schur_dynamic_increases (m k s1 s2 : ℝ)
    (hm : 0 < m) (hk : 0 < k) (h1 : 0 ≤ s1) (h2 : 0 < s2) :
    m^2+k < (m+k*s1)^2 + k*(1+s2)^2 := by
  have h : m^2 ≤ (m+k*s1)^2 := by
    apply pow_le_pow_left₀ hm.le
    linarith [mul_nonneg hk.le h1]
  have ht : (1:ℝ)^2 < (1+s2)^2 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  nlinarith only [h,mul_lt_mul_of_pos_left ht hk]

/-- Absolute line Euler reading at fixed zero-frequency compliance. -/
noncomputable def lineEulerDerivative (hbar y : ℝ) (L : SAQG.Foundation.SquaredLoads ℝ) : ℝ :=
  -(hbar/(8*Real.pi))*(1/12/(y+L.x)+1/6/(y+L.x+L.a)+
    1/6/(y+L.x+L.b)+1/12/(y+L.x+L.a+L.b))

theorem odd_ratio_larger_with_smaller_bulk (u f g : ℝ)
    (hu : 0 < u) (hf : 0 ≤ f) (hfg : f < g) :
    (u-g)/(u+g) < (u-f)/(u+f) := by
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
  nlinarith only [mul_pos hu (sub_pos.mpr hfg)]

end SAQG.Quantum
