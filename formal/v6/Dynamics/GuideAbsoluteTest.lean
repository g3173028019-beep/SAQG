import Dynamics.StaticGuide
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Complete-monotonicity and unit residue of the absolute guide test in
post:stieltjes. Every statement uses the actual spectral CDF measure. -/
namespace SAQG.Full.Dynamics
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1700000

def inverseGuideMoment (μ : Measure ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  ∫ y, ((c+y)⁻¹)^n ∂μ

private theorem power_reciprocal_deriv (y c : ℝ) (n : ℕ) (h0 : c+y ≠ 0) :
    HasDerivAt (fun x : ℝ => ((x+y)⁻¹)^n)
      (-(n:ℝ)*((c+y)⁻¹)^(n+1)) c := by
  cases n with
  | zero => simpa using hasDerivAt_const c (1:ℝ)
  | succ n =>
    have h := (((hasDerivAt_id c).add_const y).inv h0).pow (n+1)
    convert h using 1
    · funext t
      rfl
    · simp only [id_eq, Nat.add_sub_cancel]
      change -(↑(n+1):ℝ)*((c+y)⁻¹)^(n+1+1) =
        (↑(n+1):ℝ)*((c+y)⁻¹)^n*(-1/(c+y)^2)
      have e : -(1:ℝ)/(c+y)^2 = -((c+y)⁻¹)^2 := by
        rw [inv_pow, div_eq_mul_inv, neg_one_mul]
      rw [show n+1+1=n+2 by omega, pow_add, e]
      ring

theorem inverseGuideMoment_derivative (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) (a c : ℝ) (hy : ∀ᵐ y ∂μ, a≤y) (hc : -a<c) :
    HasDerivAt (inverseGuideMoment μ n) (-(n:ℝ)*inverseGuideMoment μ (n+1) c) c := by
  let r := (a+c)/2
  let U := Metric.ball c r
  have hr : 0<r := by unfold r; linarith
  have hU : U ∈ 𝓝 c := Metric.ball_mem_nhds c hr
  have hl (y : ℝ) (hy0 : a≤y) (t : ℝ) (ht : t∈U) : r≤t+y := by
    have h : |t-c|<r := by simpa [U,Metric.mem_ball,Real.dist_eq] using ht
    have ht' := (abs_lt.mp h).1
    unfold r at *
    linarith
  let F : ℝ→ℝ→ℝ := fun t y => ((t+y)⁻¹)^n
  let D : ℝ→ℝ→ℝ := fun t y => -(n:ℝ)*((t+y)⁻¹)^(n+1)
  have hF (t : ℝ) : Measurable (F t) := by unfold F; fun_prop
  have hD (t : ℝ) : Measurable (D t) := by unfold D; fun_prop
  have hi : Integrable (F c) μ := by
    refine (integrable_const ((r⁻¹)^n : ℝ)).mono' (hF c).aestronglyMeasurable ?_
    filter_upwards [hy] with y hy0
    have H := hl y hy0 c (Metric.mem_ball_self hr)
    have hz : 0<c+y := hr.trans_le H
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0≤F c y by dsimp [F]; positivity)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hz.le) (inv_anti₀ hr H) n
  have hD_bound : ∀ᵐ y ∂μ, ∀ t ∈ U, ‖D t y‖≤(n:ℝ)*(r⁻¹)^(n+1) := by
    filter_upwards [hy] with y hy0
    intro t ht
    have H := hl y hy0 t ht
    have hz : 0<t+y := hr.trans_le H
    have hn : 0 ≤ (n:ℝ) := by positivity
    dsimp [D]
    rw [abs_mul,abs_neg,abs_of_nonneg hn,
      abs_of_nonneg (show 0≤ ((t+y)⁻¹)^(n+1) by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr hz.le) (inv_anti₀ hr H) (n+1)) hn
  have hder : ∀ᵐ y ∂μ, ∀ t∈U, HasDerivAt (F · y) (D t y) t := by
    filter_upwards [hy] with y hy0
    exact fun t ht => power_reciprocal_deriv y t n (hr.trans_le (hl y hy0 t ht)).ne'
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=D)
    (bound:=fun _ => (n:ℝ)*(r⁻¹)^(n+1)) hU
    (.of_forall fun t => (hF t).aestronglyMeasurable) hi
    (hD c).aestronglyMeasurable hD_bound (integrable_const _) hder).2
  unfold D at H
  rw [integral_const_mul] at H
  exact H

theorem inverseGuideMoment_positive (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) (a c : ℝ) (hy : ∀ᵐ y ∂μ, a≤y) (hc : -a<c) :
    0 < inverseGuideMoment μ n c := by
  let f := fun y : ℝ => ((c+y)⁻¹)^n
  have ha : 0<a+c := by linarith
  have hpos : ∀ᵐ y ∂μ, 0<f y := hy.mono (fun y hy0 => by
    dsimp [f]
    exact pow_pos (inv_pos.mpr (by linarith)) _)
  have hi : Integrable f μ := by
    refine (integrable_const (((a+c)⁻¹)^n : ℝ)).mono' (by unfold f; fun_prop) ?_
    filter_upwards [hy,hpos] with y hy0 hp
    rw [Real.norm_eq_abs,abs_of_pos hp]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) (inv_anti₀ ha (by linarith)) _
  have hS : Function.support f =ᵐ[μ] (univ : Set ℝ) :=
    hpos.mono (fun y h => by simp [Function.mem_support,h.ne'])
  exact (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ hp => hp.le) hi).2
    (by rw [measure_congr hS]; simp)

theorem inverseGuide_allDerivatives (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a : ℝ) (hy : ∀ᵐ y ∂μ, a≤y) (n : ℕ) (c : ℝ) (hc : -a<c) :
    iteratedDeriv n (inverseGuideMoment μ 1) c =
      (-1:ℝ)^n * (Nat.factorial n:ℝ) * inverseGuideMoment μ (n+1) c := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (inverseGuideMoment μ 1) =ᶠ[𝓝 c]
        (fun t => ((-1:ℝ)^n*(Nat.factorial n:ℝ))*inverseGuideMoment μ (n+1) t) := by
      filter_upwards [Ioi_mem_nhds hc] with t ht
      exact ih t ht
    rw [he.deriv_eq]
    rw [((inverseGuideMoment_derivative μ (n+1) a c hy hc).const_mul
      ((-1:ℝ)^n*(Nat.factorial n:ℝ))).deriv]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    ring

theorem inverseGuide_strict_sign (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ) (hy : ∀ᵐ y ∂μ, a≤y) (n : ℕ) (c : ℝ) (hc : -a<c) :
    0 < (-1:ℝ)^n * iteratedDeriv n (inverseGuideMoment μ 1) c := by
  rw [inverseGuide_allDerivatives μ a hy n c hc]
  have he : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by
    rw [←mul_pow]
    norm_num
  have hp : 0 < (Nat.factorial n:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hm := inverseGuideMoment_positive μ (n+1) a c hy hc
  calc
    _ = ((-1:ℝ)^n*(-1:ℝ)^n)*((Nat.factorial n:ℝ)*inverseGuideMoment μ (n+1) c) := by ring
    _ > 0 := by rw [he,one_mul]; exact mul_pos hp hm

theorem inverseGuide_unit_residue (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hy : ∀ᵐ y ∂μ, 0≤y) :
    Tendsto (fun c : ℝ => c*inverseGuideMoment μ 1 c) atTop (𝓝 1) := by
  have H : Tendsto (fun c : ℝ => ∫ y, c*(c+y)⁻¹ ∂μ) atTop
      (𝓝 (∫ _ : ℝ, (1:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (.of_forall fun c => (show Measurable (fun y : ℝ => c*(c+y)⁻¹) by fun_prop).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
      filter_upwards [hy] with y hy0
      have hn : 0<c+y := add_pos_of_pos_of_nonneg hc hy0
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),←div_eq_mul_inv]
      exact (div_le_one hn).2 (le_add_of_nonneg_right hy0)
    · filter_upwards [hy] with y hy0
      have hu : Tendsto (fun c : ℝ => (c+y)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ y tendsto_id)
      have hm := (tendsto_const_nhds (x:=(1:ℝ))).sub (hu.const_mul y)
      simp only [mul_zero,sub_zero] at hm
      apply hm.congr' 
      filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
      have hn : c+y ≠ 0 := (add_pos_of_pos_of_nonneg hc hy0).ne'
      field_simp [hn]
      <;> ring
  simpa only [inverseGuideMoment,pow_one,integral_const_mul,integral_const,probReal_univ,one_smul] using H

#print axioms inverseGuideMoment_derivative
#print axioms inverseGuideMoment_positive
#print axioms inverseGuide_allDerivatives
#print axioms inverseGuide_strict_sign
#print axioms inverseGuide_unit_residue
end
end SAQG.Full.Dynamics
