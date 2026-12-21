import Dynamics.MovingShearWatsonCutoffFinite
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite window gives an explicit polynomial-exponential tail for
all ordinary coefficients. The bound is constructed independently of
the Fourier frequency and works for every requested finite inverse power. -/
noncomputable section
open MeasureTheory Set Filter Topology Polynomial
open scoped ContDiff BigOperators Polynomial
namespace SAQG.Full.Dynamics.Section30.Watson
set_option maxHeartbeats 1500000

/-- If A_k=(-g(0)) e^{-x} P_k(x)/x on the tail, this is the exact
polynomial dictated by A_{k+1}=q_k A_k+x A_k'. -/
def watsonCutoffTailPolynomial (q : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => (Polynomial.C (q k-1)-Polynomial.X)*watsonCutoffTailPolynomial q k+
      Polynomial.X*(watsonCutoffTailPolynomial q k).derivative

def watsonCutoffTailScalar (P : ℝ[X]) (x : ℝ) : ℝ := Real.exp (-x)*P.eval x / x

private theorem watson_cutoff_tail_scalar_derivative (P : ℝ[X]) (x : ℝ) (hx : x≠0) :
    HasDerivAt (watsonCutoffTailScalar P)
      (Real.exp (-x)*(P.derivative.eval x-P.eval x)/x-Real.exp (-x)*P.eval x/x^2) x := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg' x)
  have h := (he.fun_mul (P.hasDerivAt x)).fun_div (hasDerivAt_id' x) hx
  change HasDerivAt (watsonCutoffTailScalar P) _ x at h
  convert h using 1
  field_simp [hx]
  ring

theorem actual_watson_cutoff_tail_polynomial (q : ℕ → ℝ) (g B : ℝ → ℂ) (R : ℝ)
    (hg : ∀ x≥R,g x=0)
    (hB : ∀ x : ℝ, 0≤x → (x:ℂ)*B x=g x-g 0*(Real.exp (-x):ℂ)) :
    ∀ k x,max R 0<x →
      watsonSmoothCoefficient q B k x=watsonCutoffTailScalar (watsonCutoffTailPolynomial q k) x • (-g 0) := by
  intro k
  induction k with
  | zero =>
      intro x hx
      have hx0 : 0<x := (le_max_right R 0).trans_lt hx
      have hxR : R≤x := (le_max_left R 0).trans hx.le
      have hxC : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      change B x=watsonCutoffTailScalar 1 x • (-g 0)
      apply mul_left_cancel₀ hxC
      rw [hB x hx0.le,hg x hxR]
      simp only [watsonCutoffTailScalar,Polynomial.eval_one,mul_one,Complex.real_smul,
        Complex.ofReal_div,zero_sub]
      field_simp [hxC]
  | succ k ih =>
      intro x hx
      have hx0 : 0<x := (le_max_right R 0).trans_lt hx
      let P := watsonCutoffTailPolynomial q k
      have he : watsonSmoothCoefficient q B k =ᶠ[𝓝 x] (fun y => watsonCutoffTailScalar P y • (-g 0)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        exact ih y hy
      have hd := he.deriv_eq.trans ((watson_cutoff_tail_scalar_derivative P x hx0.ne').smul_const (-g 0)).deriv
      change q k • watsonSmoothCoefficient q B k x + x • deriv (watsonSmoothCoefficient q B k) x =
        watsonCutoffTailScalar (watsonCutoffTailPolynomial q (k+1)) x • (-g 0)
      rw [ih x hx,hd,smul_smul,smul_smul,←add_smul]
      congr 1
      change q k * watsonCutoffTailScalar P x+x*(Real.exp (-x)*(P.derivative.eval x-P.eval x)/x-
        Real.exp (-x)*P.eval x/x^2) = watsonCutoffTailScalar ((Polynomial.C (q k-1)-Polynomial.X)*P+
          Polynomial.X*P.derivative) x
      simp only [watsonCutoffTailScalar,Polynomial.eval_add,Polynomial.eval_sub,
        Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      field_simp [hx0.ne']
      ring

/-- Every integer polynomial reweighting has zero tail limit. For the
source exponent choose m=n+2; the divided-difference x⁻¹ leaves the
ordinary polynomial X^m P(x) divided by exp(x). -/
theorem actual_watson_cutoff_weighted_tail_tendsto (q : ℕ → ℝ) (g B : ℝ → ℂ) (R : ℝ)
    (hg : ∀ x≥R,g x=0)
    (hB : ∀ x : ℝ, 0≤x → (x:ℂ)*B x=g x-g 0*(Real.exp (-x):ℂ)) (m k : ℕ) :
    Tendsto (fun x : ℝ => x^(m+1) • watsonSmoothCoefficient q B k x) atTop (𝓝 (0:ℂ)) := by
  let P := watsonCutoffTailPolynomial q k
  have hp := (Polynomial.X^m*P).tendsto_div_exp_atTop
  have ht : Tendsto (fun x : ℝ => ((Polynomial.X^m*P).eval x / Real.exp x) • (-g 0)) atTop (𝓝 (0:ℂ)) := by
    simpa only [zero_smul] using hp.smul (tendsto_const_nhds : Tendsto (fun _ : ℝ => -g 0) atTop (𝓝 (-g 0)))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (max R 0)] with x hx
  have hx0 : 0<x := (le_max_right R 0).trans_lt hx
  rw [actual_watson_cutoff_tail_polynomial q g B R hg hB k x hx,smul_smul]
  congr 1
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,watsonCutoffTailScalar,Real.exp_neg,pow_succ]
  field_simp [hx0.ne',Real.exp_ne_zero]
  ring

private theorem cutoff_continuous_bounded_on_right_of_tendsto_zero (F : ℝ→ℂ)
    (hF : ContinuousOn F (Ici 1)) (hlim : Tendsto F atTop (𝓝 0)) :
    ∃ C : ℝ, 0≤C ∧ ∀ x≥1, ‖F x‖≤C := by
  have hl : Tendsto (fun x => ‖F x‖) atTop (𝓝 (0:ℝ)) := by simpa using hlim.norm
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hl.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)))
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=max 1 R)).exists_bound_of_continuousOn
    (hF.mono (fun _ hx => hx.1))
  refine ⟨max M 1,(show (0:ℝ)≤1 by norm_num).trans (le_max_right _ _),?_⟩
  intro x hx
  by_cases hxr : R≤x
  · exact (hR x hxr).le.trans (le_max_right _ _)
  · exact (hM x ⟨hx,(le_of_not_ge hxr).trans (le_max_right _ _)⟩).trans (le_max_left _ _)

/-- The literal smooth compact cutoff supplies all of the assembly inputs.
Taking K=n+2, m=n+2 and q_k=n+1−1/2−k gives the exact original ladder.
The one common nonnegative bound works for the finite prefix and is
chosen without any dependence on the oscillatory frequency. -/
theorem actual_watson_right_cutoff_ladder (q : ℕ→ℝ) (g : ℝ→ℂ) (R : ℝ) (K m : ℕ)
    (hg : ∀ j : ℕ, ContDiffOn ℝ j g (Ici 0)) (hR : ∀ x≥R,g x=0) :
    ∃ (A dA : ℕ→ℝ→ℂ) (C : ℝ), 0≤C ∧
      (∀ x : ℝ, 0≤x → (x:ℂ)*A 0 x=g x-g 0*(Real.exp (-x):ℂ)) ∧
      A 0 0=derivWithin (cutoffDampedDifference g) (Ici 0) 0 ∧
      (∀ k<K, ∀ x, HasDerivAt (A k) (dA k x) x) ∧
      (∀ k x, A (k+1) x=(q k:ℂ)*A k x+(x:ℂ)*dA k x) ∧
      (∀ k≤K, Continuous (A k)) ∧
      (∀ k≤K, ∀ x∈Ioc 0 1, ‖A k x‖≤C) ∧
      (∀ k≤K, ∀ x : ℝ, 1≤x → ‖A k x‖≤C*x^(-((m+1:ℕ):ℝ))) := by
  obtain ⟨B,hBc,hB,h0⟩ := actual_watson_cutoff_remainder_from_right g K hg
  let A := watsonSmoothCoefficient q B
  have hA (k : ℕ) (hk : k≤K) : Continuous (A k) :=
    (watson_smooth_coefficient_finite q B K hBc k 0 (by omega)).continuous
  have hD (k : ℕ) (hk : k<K) (x : ℝ) : HasDerivAt (A k) (deriv (A k) x) x :=
    ((watson_smooth_coefficient_finite q B K hBc k 1 (by omega)).differentiable (by decide) x).hasDerivAt
  have hEach (k : Fin (K+1)) : ∃ C : ℝ, 0≤C ∧
      (∀ x∈Icc 0 1, ‖A k x‖≤C) ∧ (∀ x : ℝ, 1≤x → ‖x^(m+1) • A k x‖≤C) := by
    have ha := hA k (Nat.lt_succ_iff.mp k.isLt)
    obtain ⟨L,hL⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn ha.continuousOn
    have hh : Continuous (fun x : ℝ => x^(m+1) • A k x) := (continuous_id.pow _).smul ha
    obtain ⟨M,hM,hm⟩ := cutoff_continuous_bounded_on_right_of_tendsto_zero _ hh.continuousOn
      (actual_watson_cutoff_weighted_tail_tendsto q g B R hR hB m k)
    exact ⟨max L M,hM.trans (le_max_right _ _),fun x hx => (hL x hx).trans (le_max_left _ _),
      fun x hx => (hm x hx).trans (le_max_right _ _)⟩
  choose C hC hSmall hTail using hEach
  let total := ∑ k : Fin (K+1), C k
  have htotal : 0≤total := Finset.sum_nonneg (fun k _ => hC k)
  have hle (k : Fin (K+1)) : C k≤total := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ k)
  refine ⟨A,fun k => deriv (A k),total,htotal,hB,h0,hD,watson_smooth_coefficient_next q B,hA,?_,?_⟩
  · intro k hk x hx
    let j : Fin (K+1) := ⟨k,by omega⟩
    exact (hSmall j x ⟨hx.1.le,hx.2⟩).trans (hle j)
  · intro k hk x hx
    let j : Fin (K+1) := ⟨k,by omega⟩
    have hp : 0<x^(m+1) := pow_pos (zero_lt_one.trans_le hx) _
    have hh := (hTail j x hx).trans (hle j)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hh
    have hm0 : (0:ℝ)≤x := zero_le_one.trans hx
    rw [Real.rpow_neg hm0,Real.rpow_natCast]
    exact (le_mul_inv_iff₀ hp).mpr (by simpa only [mul_comm] using hh)

#print axioms actual_watson_cutoff_tail_polynomial
#print axioms actual_watson_cutoff_weighted_tail_tendsto
#print axioms actual_watson_right_cutoff_ladder
end SAQG.Full.Dynamics.Section30.Watson
