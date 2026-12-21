import Dynamics.RingPressure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! A massive winding pressure is a K₀ image. For antiperiodic
transport the twice weighted alternating geometric series has
strict negative sign before integration in rapidity or squared mass.
The positive heat measure is the original ordered loaded pair law. -/
noncomputable section
open MeasureTheory Set Filter
namespace SAQG.Full.Dynamics

/-- Standard whole-line rapidity representation of K₀ on z > 0. -/
def windingKZero (z : ℝ) : ℝ := (1/2) * ∫ u : ℝ, Real.exp (-z*Real.cosh u)

theorem properTime_KZero (y d : ℝ) (hy : 0 < y) (hd : 0 < d) :
    (∫ t, t⁻¹ * Real.exp (-y*t-d^2/(4*t)) ∂ringTime) =
      2*windingKZero (d*Real.sqrt y) := by
  let b := d/(2*Real.sqrt y)
  let g := fun t : ℝ => t⁻¹ * Real.exp (-y*t-d^2/(4*t))
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have hb : 0 < b := by unfold b; positivity
  have hcoef₁ : y*b = d*Real.sqrt y/2 := by
    unfold b
    have hs := Real.sq_sqrt hy.le
    field_simp
    nlinarith
  have hcoef₂ : d^2/(4*b) = d*Real.sqrt y/2 := by
    unfold b
    field_simp
    ring
  have hbscale := (integral_comp_mul_left_Ioi' g 0 hb).symm
  calc
    _ = b * ∫ t in Ioi 0, g (b*t) := by
      simpa only [ringTime,g,smul_eq_mul,mul_zero] using hbscale
    _ = ∫ t in Ioi 0, t⁻¹ * Real.exp (-(d*Real.sqrt y)*Real.cosh (Real.log t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      have ht' : 0 < t := ht
      unfold g
      rw [Real.cosh_eq,Real.exp_neg,Real.exp_log ht',mul_inv,← mul_assoc b (b⁻¹*t⁻¹)]
      rw [show b*(b⁻¹*t⁻¹) = t⁻¹ by rw [← mul_assoc,mul_inv_cancel₀ hb.ne',one_mul]]
      apply congrArg (fun z => t⁻¹ * Real.exp z)
      rw [show d^2/(4*(b*t)) = (d^2/(4*b))/t by ring]
      rw [show -y*(b*t) = -(y*b)*t by ring,hcoef₁,hcoef₂]
      ring
    _ = _ := by
      have H := integral_comp_log_Ioi_zero (fun u : ℝ => Real.exp (-(d*Real.sqrt y)*Real.cosh u))
      simpa only [smul_eq_mul,windingKZero,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] using H

private theorem cosh_lower_square (u : ℝ) : u^2/2 ≤ Real.cosh u := by
  have H := (Real.hasSum_cosh u).summable.sum_le_tsum {1} (fun n _ => by
    exact div_nonneg (by rw [pow_mul]; positivity) (by positivity))
  rw [(Real.hasSum_cosh u).tsum_eq] at H
  norm_num at H ⊢
  exact H

theorem alternating_square_geometric (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    (∑' n : ℕ, (n:ℝ)^2*(-q)^n) = -(q*(1-q)/(1+q)^3) := by
  have h : ‖-q‖ < 1 := by rwa [norm_neg,Real.norm_of_nonneg hq.le]
  rw [tsum_pow_mul_geometric_of_norm_lt_one 2 h]
  norm_num [Finset.sum_range_succ,Nat.stirlingSecond]
  field_simp
  ring

def rapidityWinding (c u : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)^2*(-Real.exp (-c*Real.cosh u))^n

private def rapidityWindingBound (c : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)^2*Real.exp (-(c/2)*(n:ℝ))

private def rapidityGaussian (c u : ℝ) : ℝ := Real.exp (-(c/4)*u^2)

private theorem rapidityWindingBound_summable (c : ℝ) (hc : 0 < c) :
    Summable (rapidityWindingBound c) := by
  exact Real.summable_pow_mul_exp_neg_nat_mul 2 (by linarith : 0 < c/2)

private theorem rapidityGaussian_integrable (c : ℝ) (hc : 0 < c) :
    Integrable (rapidityGaussian c) :=
  integrable_exp_neg_mul_sq (by linarith : 0 < c/4)

private theorem rapidityWinding_bound (c u : ℝ) (hc : 0 < c) (n : ℕ) :
    ‖rapidityWinding c u n‖ ≤ rapidityWindingBound c n*rapidityGaussian c u := by
  cases n with
  | zero => simp [rapidityWinding,rapidityWindingBound]
  | succ n =>
    have hN : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hU := cosh_lower_square u
    have hC := Real.one_le_cosh u
    have hn : (0:ℝ) ≤ (n+1:ℕ) := by positivity
    have h := mul_le_mul_of_nonneg_left
      (show (1/2:ℝ)+u^2/4 ≤ Real.cosh u by linarith) hn
    have H : (1:ℝ)/2*((n+1:ℕ):ℝ)+u^2/4 ≤ ((n+1:ℕ):ℝ)*Real.cosh u := by
      have H' := mul_nonneg (sub_nonneg.2 hN) (sq_nonneg u)
      nlinarith
    unfold rapidityWinding rapidityWindingBound rapidityGaussian
    simp only [norm_mul,norm_pow,norm_neg,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Nat.cast_nonneg (α:=ℝ) _), ← Real.exp_natCast_mul]
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    have Z := mul_le_mul_of_nonneg_left H hc.le
    nlinarith

theorem rapidityWinding_integrable (c : ℝ) (hc : 0 < c) (n : ℕ) :
    Integrable (fun u => rapidityWinding c u n) := by
  apply ((rapidityGaussian_integrable c hc).const_mul (rapidityWindingBound c n)).mono'
  · unfold rapidityWinding
    exact (show Continuous (fun u => (n:ℝ)^2*(-Real.exp (-c*Real.cosh u))^n) by fun_prop).aestronglyMeasurable
  · exact ae_of_all _ (fun u => rapidityWinding_bound c u hc n)

theorem rapidityWinding_absolute_integrals (c : ℝ) (hc : 0 < c) :
    Summable (fun n => ∫ u, ‖rapidityWinding c u n‖) := by
  refine ((rapidityWindingBound_summable c hc).mul_right (∫ u, rapidityGaussian c u)).of_norm_bounded ?_
  intro n
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)), ← integral_const_mul]
  exact integral_mono ((rapidityWinding_integrable c hc n).norm)
    ((rapidityGaussian_integrable c hc).const_mul _) (fun u => rapidityWinding_bound c u hc n)

theorem rapidityWinding_sum_exact (c u : ℝ) (hc : 0 < c) :
    (∑' n, rapidityWinding c u n) =
      -(Real.exp (-c*Real.cosh u)*(1-Real.exp (-c*Real.cosh u))/
        (1+Real.exp (-c*Real.cosh u))^3) := by
  exact alternating_square_geometric _ (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (Real.cosh_pos _)))

private theorem integral_negative_of_ae_negative {μ : Measure ℝ} {f : ℝ → ℝ}
    (hi : Integrable f μ) (hn : ∀ᵐ u ∂μ, f u < 0) (hp : 0 < μ univ) :
    (∫ u, f u ∂μ) < 0 := by
  have hpos : ∀ᵐ u ∂μ, 0 < -f u := hn.mono (fun u hu => neg_pos.2 hu)
  have hs : Function.support (fun u => -f u) =ᵐ[μ] univ := by
    filter_upwards [hpos] with u hu
    have hne : f u ≠ 0 := (neg_pos.mp hu).ne
    simp [Function.mem_support,hne]
  have H := (integral_pos_iff_support_of_nonneg_ae (hpos.mono (fun u hu => hu.le)) hi.neg).2
    ((measure_congr hs).symm ▸ hp)
  rwa [integral_neg,neg_pos] at H

theorem rapidityWinding_integrated_sum_negative (c : ℝ) (hc : 0 < c) :
    (∑' n, ∫ u, rapidityWinding c u n) < 0 := by
  rw [integral_tsum_of_summable_integral_norm (rapidityWinding_integrable c hc)
    (rapidityWinding_absolute_integrals c hc)]
  apply integral_negative_of_ae_negative
  · apply ((rapidityGaussian_integrable c hc).const_mul (∑' n, rapidityWindingBound c n)).mono'
    · simp_rw [rapidityWinding_sum_exact c _ hc]
      let q := fun u => Real.exp (-c*Real.cosh u)
      have hq : Continuous q := by unfold q; fun_prop
      have h1 : Continuous (fun _ : ℝ => (1:ℝ)) := continuous_const
      have H := ((hq.mul (h1.sub hq)).div ((h1.add hq).pow 3)
        (fun u => pow_ne_zero 3 (show 1+q u ≠ 0 from ne_of_gt (add_pos one_pos (Real.exp_pos _))))).neg
      exact H.aestronglyMeasurable
    · exact ae_of_all _ (fun u => by
        have B := (rapidityWindingBound_summable c hc).mul_right (rapidityGaussian c u)
        have H := B.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => rapidityWinding_bound c u hc n)
        refine (norm_tsum_le_tsum_norm H).trans ?_
        rw [← tsum_mul_right]
        exact H.tsum_le_tsum (fun n => rapidityWinding_bound c u hc n) B)
  · exact ae_of_all _ (fun u => by
      rw [rapidityWinding_sum_exact c u hc]
      have hq := Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (Real.cosh_pos u))
      have hq' : 0 < 1-Real.exp (-c*Real.cosh u) := sub_pos.2 hq
      exact neg_neg_of_pos (by positivity))
  · rw [Real.volume_univ]
    simp

def pointRingHeat (y δ : ℝ) (hd : 0 < δ) (hy : δ ≤ y) : PositiveRingHeat where
  H := fun t => Real.exp (-y*t)
  measurable := by fun_prop
  amplitude := 1
  gap := δ
  amplitude_pos := one_pos
  gap_pos := hd
  bounds := fun t ht => ⟨Real.exp_pos _, by
    rw [one_mul]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hy) ht.le])⟩

def pointPressure (y : ℝ) (w : ℤ) (l : ℝ) : ℝ :=
  ∫ t, 2*ringRadius w l t*(Real.exp (-y*t)*Real.exp (-ringRadius w l t)) ∂ringTime

theorem pointPressure_KZero (y l : ℝ) (n : ℕ) (hy : 0 < y) (hl : 0 < l) (hn : n ≠ 0) :
    pointPressure y (n:ℤ) l = ((n:ℝ)*l)^2 * windingKZero ((n:ℝ)*l*Real.sqrt y) := by
  let d := (n:ℝ)*l
  have hd : 0 < d := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) hl
  calc
    _ = (d^2/2) * ∫ t, t⁻¹*Real.exp (-y*t-d^2/(4*t)) ∂ringTime := by
      unfold pointPressure
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      unfold ringRadius d
      rw [Int.cast_natCast, ← Real.exp_add]
      rw [show -y*t+-(((n:ℝ)*l)^2/(4*t)) = -y*t-((n:ℝ)*l)^2/(4*t) by ring]
      ring
    _ = _ := by rw [properTime_KZero y d hy hd]; ring

theorem pointPressure_antiperiodic_negative (y l : ℝ) (hy : 0 < y) (hl : 0 < l) :
    (∑' w : ℤ, Real.cos ((w:ℝ)*Real.pi)*pointPressure y w l) < 0 := by
  let f := fun w : ℤ => Real.cos ((w:ℝ)*Real.pi)*pointPressure y w l
  let F := fun n : ℕ => f (n:ℤ)
  let c := l*Real.sqrt y
  have hc : 0 < c := mul_pos hl (Real.sqrt_pos.2 hy)
  have hS : Summable f := windingPressure_summable (pointRingHeat y y hy le_rfl) Real.pi l hl
  have hF : Summable F := (summable_int_iff_summable_nat_and_neg.mp hS).1
  have he : f.Even := by
    intro w
    simp [f,pointPressure,Int.cast_neg,neg_mul,Real.cos_neg,ringRadius]
  have h0 : f 0 = 0 := by simp [f,pointPressure,ringRadius]
  have hcoeff (n : ℕ) : F n = (l^2/2) * ∫ u, rapidityWinding c u n := by
    by_cases h : n = 0
    · subst n
      simp [F,h0,rapidityWinding]
    unfold F f
    rw [pointPressure_KZero y l n hy hl h,Int.cast_natCast,Real.cos_nat_mul_pi,windingKZero]
    simp only [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    unfold rapidityWinding c
    rw [neg_pow (Real.exp (-(l*Real.sqrt y)*Real.cosh u)), ← Real.exp_natCast_mul]
    have hex : -((n:ℝ)*l*Real.sqrt y)*Real.cosh u =
      (n:ℝ)*(-(l*Real.sqrt y)*Real.cosh u) := by ring
    rw [hex]
    ring
  have hN : (∑' n, F n) < 0 := by
    simp_rw [hcoeff]
    rw [tsum_mul_left]
    exact mul_neg_of_pos_of_neg (by positivity) (rapidityWinding_integrated_sum_negative c hc)
  change (∑' w, f w) < 0
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat he hS,h0,zero_add]
  have hP : (∑' n : ℕ+, f n) = ∑' n, F n := by
    have H := (tsum_pnat_eq_tsum_succ (f := F))
    rw [hF.tsum_eq_zero_add]
    simpa only [F,Nat.cast_zero,h0,zero_add] using H
  rw [hP]
  simpa only [two_nsmul,two_mul] using mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2) hN

#print axioms properTime_KZero
#print axioms pointPressure_antiperiodic_negative
end SAQG.Full.Dynamics
