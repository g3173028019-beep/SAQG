import Gravity.ReggeChain
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Real analysis used in the smooth-history clause of normal:weak. This
specializes the sequence test to topology, and derives the actual symmetric
Taylor errors from bounded third real derivatives. -/
namespace SAQG.Sections.Gravity
open Set MeasureTheory Filter Topology
open SAQG.Gravity

theorem converges_tendsto (f : ℕ → ℝ) (x : ℝ) :
    converges f x ↔ Tendsto f atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro hf e he
    obtain ⟨N,hN⟩ := hf (e/2) (by linarith)
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨lo,hi⟩ := hN n hn
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  · intro hf e he
    obtain ⟨N,hN⟩ := hf e he
    refine ⟨N,fun n hn => ?_⟩
    have h := hN n hn
    rw [Real.dist_eq,abs_lt] at h
    exact ⟨h.1.le,h.2.le⟩

/-- The distributional weak comparison: after moving the derivatives onto the
test, the signed residual is the integral of a *coefficient error* times one
fixed bounded test derivative. Uniform coefficient error then suffices. This
does not derive the Lorentzian hinge jump as that distributional pairing. -/
theorem weak_coefficient_transfer {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : ℕ → X → ℝ) (g ψ : X → ℝ)
    (M : ℝ) (hM : 0≤M)
    (fi : ∀ n, Integrable (fun x => f n x*ψ x) μ)
    (gi : Integrable (fun x => g x*ψ x) μ)
    (bound : ∀ᵐ x ∂μ, |ψ x|≤M)
    (uniform : ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ᵐ x ∂μ, |f n x-g x|≤ε) :
    Tendsto (fun n => ∫ x, f n x*ψ x ∂μ) atTop (𝓝 (∫ x, g x*ψ x ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro e he
  let A := M*μ.real univ
  have hA : 0≤A := mul_nonneg hM MeasureTheory.measureReal_nonneg
  let d := e/(1+A)
  have hd : 0 < d := div_pos he (by linarith)
  obtain ⟨N,hN⟩ := uniform d hd
  refine ⟨N,fun n hn => ?_⟩
  have ae : ∀ᵐ x ∂μ, ‖f n x * ψ x - g x * ψ x‖ ≤ d*M := by
    filter_upwards [hN n hn,bound] with x hx hy
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hd.le
  have h := norm_integral_le_of_norm_le_const (μ:=μ) ae
  rw [integral_sub (fi n) gi, Real.norm_eq_abs] at h
  rw [Real.dist_eq]
  refine h.trans_lt ?_
  calc
    d*M*μ.real univ = d*A := by dsimp [A]; ring
    _ < d*(1+A) := mul_lt_mul_of_pos_left (by linarith) hd
    _ = e := by dsimp [d]; field_simp

/-- Order-two Taylor polynomial evaluated on the segment from 0 to t. -/
private theorem poly2 (f : ℝ → ℝ) (t : ℝ) (ht : t≠0)
    (smooth : ContDiff ℝ 3 f) :
    taylorWithinEval f 2 (uIcc 0 t) 0 t =
      f 0+iteratedDeriv 1 f 0*t + iteratedDeriv 2 f 0*t^2/2 := by
  have hu : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc (Ne.symm ht)
  have h0 : (0:ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have h1 := iteratedDerivWithin_eq_iteratedDeriv (n:=1) hu
    ((smooth.of_le (by norm_num : (1 : WithTop ℕ∞)≤3)).contDiffAt) h0
  have h2 := iteratedDerivWithin_eq_iteratedDeriv (n:=2) hu
    ((smooth.of_le (by norm_num : (2 : WithTop ℕ∞)≤3)).contDiffAt) h0
  change taylorWithinEval f ((0+1)+1) (uIcc 0 t) 0 t = _
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,h1,h2]
  simp only [zero_add,sub_zero,smul_eq_mul]
  norm_num
  ring

private theorem thirdRem (f : ℝ → ℝ) (r C t : ℝ) (ht : t≠0)
    (htr : |t|≤r) (_hC : 0≤C) (smooth : ContDiff ℝ 3 f)
    (bound : ∀ v, |v|≤r → |iteratedDeriv 3 f v|≤C) :
    |f t-(f 0+iteratedDeriv 1 f 0*t+iteratedDeriv 2 f 0*t^2/2)| ≤ C*|t|^3/6 := by
  have hd : ContDiffOn ℝ ((2 : WithTop ℕ∞)+1) f (uIcc 0 t) := by
    convert smooth.contDiffOn (s:=uIcc 0 t) using 1
    decide
  obtain ⟨v,hv,hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) (Ne.symm ht) hd
  rw [←poly2 f t ht smooth,hT]
  have hv0 := uIoo_subset_uIcc_self hv
  have hva : |v| ≤ r := by
    rw [abs_le]
    have hr2 : 0≤r := (abs_nonneg t).trans htr
    rw [abs_le] at htr
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h] at hv0
      exact ⟨by linarith [hv0.1],by linarith [hv0.2]⟩
    · rw [uIcc_of_ge h] at hv0
      exact ⟨by linarith [hv0.1],by linarith [hv0.2]⟩
  simp only [sub_zero,abs_div,abs_mul,abs_pow]
  norm_num
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bound v hva) (pow_nonneg (abs_nonneg t) 3)) (by norm_num)

theorem actual_second_difference (f : ℕ → ℝ → ℝ) (r C : ℝ) (hr : 0<r) (hC : 0≤C)
    (smooth : ∀ n, ContDiff ℝ 3 (f n))
    (bound : ∀ n t, |t|≤r → |iteratedDeriv 3 (f n) t|≤C) :
    uniformSecond f (fun n => iteratedDeriv 2 (f n) 0) := by
  apply uniform_of_cubic _ _ C r hC hr
  intro n d hd hrd
  have hp := thirdRem (f n) r C d hd.ne' (by rwa [abs_of_pos hd]) hC (smooth n) (bound n)
  have hm := thirdRem (f n) r C (-d) (by linarith) (by rwa [abs_neg,abs_of_pos hd]) hC (smooth n) (bound n)
  rw [abs_of_pos hd,abs_le] at hp
  rw [abs_neg,abs_of_pos hd,abs_le] at hm
  have k : 0≤C*(d*d*d) := mul_nonneg hC (mul_nonneg (mul_nonneg hd.le hd.le) hd.le)
  unfold close centered
  exact ⟨by nlinarith [hp.2,hm.2],by nlinarith [hp.1,hm.1]⟩

/-- Real-topological statement about the second variations of the same weighted
Regge action on smooth sampled histories (no arbitrary discrete solutions). -/
theorem real_hessian_chain (P : SampledHistory (K:=ℝ)) (L : LocalChartEstimates P) (hF : 0≤P.F)
    (r C : ℝ) (hr : 0<r) (hC : 0≤C)
    (meshSmooth : ∀ n, ContDiff ℝ 3 (P.action n))
    (bulkSmooth : ContDiff ℝ 3 (fun t => P.F*L.smoothIntegral t))
    (meshBound : ∀ n t, |t|≤r → |iteratedDeriv 3 (P.action n) t|≤C)
    (bulkBound : ∀ t, |t|≤r → |iteratedDeriv 3 (fun t => P.F*L.smoothIntegral t) t|≤C) :
    Tendsto (fun n => iteratedDeriv 2 (P.action n) 0) atTop
      (𝓝 (iteratedDeriv 2 (fun t => P.F*L.smoothIntegral t) 0)) := by
  apply (converges_tendsto _ _).mp
  apply hessian_limit (s:=fun t => P.F*L.smoothIntegral t)
  · exact weak_calibrated_action P L hF
  · exact actual_second_difference _ r C hr hC meshSmooth meshBound
  · exact actual_second_difference _ r C hr hC (fun _ => bulkSmooth) (fun _ => bulkBound)

end SAQG.Sections.Gravity

namespace SAQG.Sections.Gravity
open Set Filter Topology SAQG.Gravity

theorem actual_first_difference (f : ℕ → ℝ → ℝ) (r C : ℝ) (hr : 0<r) (hC : 0≤C)
    (smooth : ∀ n, ContDiff ℝ 3 (f n))
    (bound : ∀ n t, |t|≤r → |iteratedDeriv 3 (f n) t|≤C) :
    uniformFirst f (fun n => iteratedDeriv 1 (f n) 0) := by
  intro e he
  let R := min r (min 1 (e/(C+1)))
  have hcp : 0<C+1 := by linarith
  have hR : 0<R := by dsimp [R]; exact lt_min hr (lt_min one_pos (div_pos he hcp))
  have hRr : R≤r := min_le_left _ _
  have hR1 : R≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hRe : R≤e/(C+1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R,hR,?_⟩
  intro d hd hrd n
  have hr' : d≤r := hrd.trans hRr
  have h1 : d≤1 := hrd.trans hR1
  have ha : d*(C+1)≤e := (le_div_iff₀ hcp).mp (hrd.trans hRe)
  have hCd : C*d≤e := by linarith
  have hdd : d*d≤d := by
    have h := mul_le_mul_of_nonneg_right h1 hd.le
    simpa using h
  have hCb : C*(d*d)≤e := (mul_le_mul_of_nonneg_left hdd hC).trans hCd
  have hCe := mul_le_mul_of_nonneg_right hCb hd.le
  have hp := thirdRem (f n) r C d hd.ne' (by rwa [abs_of_pos hd]) hC (smooth n) (bound n)
  have hm := thirdRem (f n) r C (-d) (by linarith) (by rwa [abs_neg,abs_of_pos hd]) hC (smooth n) (bound n)
  rw [abs_of_pos hd,abs_le] at hp
  rw [abs_neg,abs_of_pos hd,abs_le] at hm
  unfold close
  have he₀ := mul_nonneg he.le hd.le
  exact ⟨by nlinarith [hp.2,hm.1],by nlinarith [hp.1,hm.2]⟩

theorem real_first_variation_chain (P : SampledHistory (K:=ℝ)) (L : LocalChartEstimates P) (hF : 0≤P.F)
    (r C : ℝ) (hr : 0<r) (hC : 0≤C)
    (meshSmooth : ∀ n, ContDiff ℝ 3 (P.action n))
    (bulkSmooth : ContDiff ℝ 3 (fun t => P.F*L.smoothIntegral t))
    (meshBound : ∀ n t, |t|≤r → |iteratedDeriv 3 (P.action n) t|≤C)
    (bulkBound : ∀ t, |t|≤r → |iteratedDeriv 3 (fun t => P.F*L.smoothIntegral t) t|≤C) :
    Tendsto (fun n => iteratedDeriv 1 (P.action n) 0) atTop
      (𝓝 (iteratedDeriv 1 (fun t => P.F*L.smoothIntegral t) 0)) := by
  apply (converges_tendsto _ _).mp
  apply first_limit (s:=fun t => P.F*L.smoothIntegral t)
  · exact weak_calibrated_action P L hF
  · exact actual_first_difference _ r C hr hC meshSmooth meshBound
  · exact actual_first_difference _ r C hr hC (fun _ => bulkSmooth) (fun _ => bulkBound)
end SAQG.Sections.Gravity
