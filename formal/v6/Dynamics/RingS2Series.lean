import Dynamics.RingS2Hyperbolic
import Dynamics.RingBessel

/-! The literal S₂ winding series, its rapidity marginal, and the
large-circle bound. Uses the K₀ function already identified with
the same pressure images. The n=0 summand is identically zero. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SAQG.Full.Dynamics.RingS2
set_option maxHeartbeats 1000000

theorem H_rational (t : ℝ) (ht : 0 < t) :
    H t = Real.exp (-t)*(1+Real.exp (-t))/(1-Real.exp (-t))^3 := by
  let p := Real.exp (t/2)
  let q := Real.exp (-t)
  have hp : 0 < p := Real.exp_pos _
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have he : Real.exp (-(t/2)) = p⁻¹ := Real.exp_neg _
  have he' : p⁻¹ = p*q := by
    rw [← he]
    unfold p q
    rw [← Real.exp_add]
    congr 1
    ring
  have hP : p^2*q=1 := by
    unfold p q
    rw [pow_two,← Real.exp_add,← Real.exp_add,show t/2+t/2+-t=0 by ring,Real.exp_zero]
  unfold H
  rw [Real.cosh_eq,Real.sinh_eq,he,he']
  change ((p+p*q)/2)/(4*((p-p*q)/2)^3) = q*(1+q)/(1-q)^3
  rw [show p+p*q=p*(1+q) by ring,show p-p*q=p*(1-q) by ring]
  calc
    _ = (1+q)/(p^2*(1-q)^3) := by
      field_simp [hp.ne', sub_ne_zero.2 hq1.ne']; ring
    _ = (q*(1+q))/(p^2*q*(1-q)^3) := by
      field_simp [hp.ne',hq.ne',sub_ne_zero.2 hq1.ne']
    _ = _ := by rw [hP,one_mul]

theorem H_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (n:ℝ)^2 * Real.exp (-(n:ℝ)*t)) (H t) := by
  have hq : ‖Real.exp (-t)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.2 (by linarith)
  rw [H_rational t ht]
  convert hasSum_sq_mul_geometric_of_norm_lt_one hq using 1
  funext n
  rw [← Real.exp_natCast_mul]
  congr 2
  ring

def S2 (r : ℝ) : ℝ := ∑' n : ℕ, (n:ℝ)^2 * windingKZero ((n:ℝ)*r)

private def e (r : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (n:ℝ)^2 * Real.exp (-(n:ℝ)*(r*Real.cosh y))

private theorem e_eq_norm (r : ℝ) (n : ℕ) (y : ℝ) : e r n y = ‖rapidityWinding r y n‖ := by
  unfold e rapidityWinding
  simp only [norm_mul,norm_pow,norm_neg,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Nat.cast_nonneg (α:=ℝ) _), ← Real.exp_natCast_mul]
  congr 2
  ring

theorem S2_marginal (r : ℝ) (hr : 0 < r) :
    S2 r = (1/2)*∫ y : ℝ, H (r*Real.cosh y) := by
  have hi (n : ℕ) : Integrable (e r n) :=
    (rapidityWinding_integrable r hr n).norm.congr
      (Eventually.of_forall fun y => (e_eq_norm r n y).symm)

  have hs : Summable (fun n : ℕ => ∫ y, ‖e r n y‖) := by
    simp_rw [e_eq_norm,norm_norm]
    exact rapidityWinding_absolute_integrals r hr
  have he (n : ℕ) : (n:ℝ)^2 * windingKZero ((n:ℝ)*r) = (1/2)*∫ y, e r n y := by
    have he' (y : ℝ) : e r n y = (n:ℝ)^2*Real.exp (-((n:ℝ)*r)*Real.cosh y) := by
      unfold e
      congr 2
      ring
    simp_rw [windingKZero,he',integral_const_mul,mul_left_comm ((n:ℝ)^2) (1/2:ℝ)]
  unfold S2
  simp_rw [he]
  rw [tsum_mul_left,integral_tsum_of_summable_integral_norm hi hs]
  apply congrArg (((1/2):ℝ) * ·)
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => (H_hasSum _ (mul_pos hr (Real.cosh_pos _))).tsum_eq)

theorem H_exp_upper (c t : ℝ) (hc : 0 < c) (hct : c ≤ t) :
    H t ≤ (2/(1-Real.exp (-c))^3)*Real.exp (-t) := by
  have ht := hc.trans_le hct
  have hq := Real.exp_le_exp.2 (neg_le_neg hct)
  have h1 : 0 < 1-Real.exp (-c) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have h2 : 0 < 1-Real.exp (-t) := lt_of_lt_of_le h1 (by linarith)
  rw [H_rational t ht]
  calc
    _ ≤ Real.exp (-t)*2/(1-Real.exp (-t))^3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith [Real.exp_lt_one_iff.2 (show -t < 0 by linarith)]
    _ ≤ Real.exp (-t)*2/(1-Real.exp (-c))^3 := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ h1.le (by linarith) 3)
    _ = _ := by ring

theorem cosh_lower_sq (y : ℝ) : y^2/2 ≤ Real.cosh y := by
  have H := (Real.hasSum_cosh y).summable.sum_le_tsum {1} (fun n _ => by
    exact div_nonneg (by rw [pow_mul]; positivity) (by positivity))
  rw [(Real.hasSum_cosh y).tsum_eq] at H
  norm_num at H ⊢
  exact H

theorem S2_marginal_integrable (r : ℝ) (hr : 0 < r) :
    Integrable (fun y : ℝ => H (r*Real.cosh y)) := by
  have hp (y : ℝ) : 0 < r*Real.cosh y := mul_pos hr (Real.cosh_pos y)
  have hc : Continuous (fun y : ℝ => H (r*Real.cosh y)) := by
    have hC : Continuous (fun y => r*Real.cosh y/2) := (Real.continuous_cosh.const_mul r).div_const 2
    exact (Real.continuous_cosh.comp hC).div
      (((Real.continuous_sinh.comp hC).pow 3).const_mul 4)
      (fun y => mul_ne_zero (by norm_num) (pow_ne_zero _
        (Real.sinh_pos_iff.2 (show 0 < r*Real.cosh y/2 by linarith [hp y])).ne'))
  apply ((integrable_exp_neg_mul_sq (b:=r/2) (by positivity)).const_mul
    (2/(1-Real.exp (-r))^3)).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (H_pos (hp y)).le]
    have hy : r ≤ r*Real.cosh y := by nlinarith [mul_nonneg hr.le (sub_nonneg.2 (Real.one_le_cosh y))]
    have he : -(r*Real.cosh y) ≤ -(r/2)*y^2 := by
      nlinarith [mul_nonneg hr.le (sub_nonneg.2 (cosh_lower_sq y))]
    refine (H_exp_upper r _ hr hy).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 he) (by
      have h : 0 < 1-Real.exp (-r) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      positivity)

theorem S2_pos (r : ℝ) (hr : 0 < r) : 0 < S2 r := by
  rw [S2_marginal r hr]
  apply mul_pos (by norm_num)
  have hp (y : ℝ) := H_pos (mul_pos hr (Real.cosh_pos y))
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun y => (hp y).le)
    (S2_marginal_integrable r hr)).2
  have he : Function.support (fun y => H (r*Real.cosh y)) = univ := by
    ext y
    simp [(hp y).ne']
  rw [he]
  simp

theorem H_two_le (t : ℝ) (ht : 0 < t) : H (2*t) ≤ Real.exp (-t)*H t := by
  rw [← (H_hasSum (2*t) (by positivity)).tsum_eq,← (H_hasSum t ht).tsum_eq,← tsum_mul_left]
  refine (H_hasSum (2*t) (by positivity)).summable.tsum_le_tsum ?_
    ((H_hasSum t ht).summable.mul_left _)
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have hn : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    rw [mul_left_comm (Real.exp (-t)),← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) (sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.2 hn) ht.le]

def ratio (r : ℝ) : ℝ := S2 (2*r)/S2 r

theorem ratio_upper (r : ℝ) (hr : 0 < r) : ratio r ≤ Real.exp (-r) := by
  unfold ratio
  apply (div_le_iff₀ (S2_pos r hr)).2
  rw [S2_marginal _ (by positivity : 0 < 2*r),S2_marginal r hr,mul_left_comm (Real.exp (-r))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← integral_const_mul]
  refine integral_mono (S2_marginal_integrable (2*r) (by positivity)) ((S2_marginal_integrable r hr).const_mul _) ?_
  intro y
  change H ((2*r)*Real.cosh y) ≤ Real.exp (-r)*H (r*Real.cosh y)
  rw [mul_assoc]
  refine (H_two_le _ (mul_pos hr (Real.cosh_pos _))).trans ?_
  have he : -(r*Real.cosh y) ≤ -r := by
    nlinarith [mul_nonneg hr.le (sub_nonneg.2 (Real.one_le_cosh y))]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 he) (H_pos (mul_pos hr (Real.cosh_pos y))).le

theorem ratio_atTop : Tendsto ratio atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (div_pos (S2_pos (2*r) (by positivity)) (S2_pos r hr)).le
  · exact (eventually_gt_atTop (0:ℝ)).mono fun r hr => ratio_upper r hr

#print axioms H_hasSum
#print axioms S2_marginal
#print axioms S2_marginal_integrable
#print axioms ratio_atTop
end SAQG.Full.Dynamics.RingS2
