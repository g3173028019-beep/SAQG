import Dynamics.MovingGapCharge
import Dynamics.GuideSectionSix

/-! Actual inverse-gap series at a narrow packet's mean, not a Taylor premise. -/
namespace SAQG.Full.Dynamics
open Set MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1100000

private theorem measured_inv_moment_integrable {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (C : A → ℝ) (hm : Measurable C)
    (hC : ∀ᵐ a ∂μ, 0≤C a) (x : ℝ) (hx : 0<x) (n : ℕ) :
    Integrable (fun a => ((x+C a)^n)⁻¹) μ := by
  refine (integrable_const ((x^n)⁻¹:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hC] with a ha
  have hp : 0<x+C a := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity : 0≤(x+C a)^n))]
  exact inv_anti₀ (pow_pos hx n) (pow_le_pow_left₀ hx.le (by linarith) n)

private theorem measured_recip_taylor {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (C : A → ℝ) (hm : Measurable C)
    (hC : ∀ᵐ a ∂μ, 0≤C a) (x t : ℝ) (hx : 0<x) (ht : |t|≤x/2) :
    let m := fun s (n : ℕ) => ∫ a, ((s+C a)^n)⁻¹ ∂μ
    |m (x+t) 1-m x 1 + t*m x 2-t^2*m x 3| ≤
      μ.real univ*(2*|t|^3/x^4) := by
  intro m
  let r := fun a => ((x+t+C a)^1)⁻¹-((x+C a)^1)⁻¹
    + t*((x+C a)^2)⁻¹ - t^2*((x+C a)^3)⁻¹
  have hxt : x/2≤x+t := by linarith [(abs_le.mp ht).1]
  have hxt' : 0<x+t := by linarith
  have i1 := measured_inv_moment_integrable μ C hm hC (x+t) hxt' 1
  have i2 := measured_inv_moment_integrable μ C hm hC x hx 1
  have i3 := (measured_inv_moment_integrable μ C hm hC x hx 2).const_mul t
  have i4 := (measured_inv_moment_integrable μ C hm hC x hx 3).const_mul (t^2)
  have ir : Integrable r μ := ((i1.sub i2).add i3).sub i4
  have hR : (∫ a, r a ∂μ) = m (x+t) 1-m x 1 + t*m x 2-t^2*m x 3 := by
    unfold r m
    have h₁ := integral_sub ((i1.sub i2).add i3) i4
    have h₂ := integral_add (i1.sub i2) i3
    have h₃ := integral_sub i1 i2
    simp only [Pi.sub_apply,Pi.add_apply] at h₁ h₂ h₃
    rw [h₁,h₂,h₃,integral_const_mul,integral_const_mul]
  rw [← hR]
  calc
    |∫ a, r a ∂μ| ≤ ∫ a, |r a| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : A, 2*|t|^3/x^4 ∂μ := by
      refine integral_mono_ae ir.abs (integrable_const _) ?_
      filter_upwards [hC] with a ha
      have hp : 0<x+C a := by linarith
      have hq : 0<x+t+C a := by linarith
      have e : r a = -t^3 / ((x+C a)^3*(x+t+C a)) := by
        unfold r
        simp only [pow_one]
        field_simp [hp.ne', hq.ne']
        ring
      rw [e,abs_div,abs_neg,abs_pow,abs_of_pos (mul_pos (pow_pos hp 3) hq)]
      have hB : x^4/2≤(x+C a)^3*(x+t+C a) := by
        have H : x^3*(x/2)≤(x+C a)^3*(x+t+C a) :=
          mul_le_mul (pow_le_pow_left₀ hx.le (by linarith) _) (by linarith)
            (by positivity) (by positivity)
        convert H using 1
        ring
      calc
        _ ≤ |t|^3/(x^4/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hB
        _ = _ := by ring
    _ = _ := by rw [integral_const,smul_eq_mul]

private def packetExposure (P : Support ℝ) (a b d : ℝ) (hd : 0<d)
    (hg : ∀ j ∈ P.levels, d≤j.mass^2) : Measure ((ℝ×ℝ)×ℝ) :=
  (exposureMeasure a b).prod (guideCDF P d hd hg).measure

private def packetGap (q : (ℝ×ℝ)×ℝ) := q.2+q.1.1+q.1.2

theorem actual_pair_narrow_pointwise_remainder (P : Support ℝ)
    (M x t a b d : ℝ) (hM : 0<M) (hx : 0<x)
    (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ j ∈ P.levels, d≤j.mass^2) (ht : |t|≤x/2) :
    let F := fun y => M*guideWorkJ P y a b/(4*Real.pi)
    |F (x+t)-F x-t*deriv F x-(t^2/2)*deriv (deriv F) x| ≤
      pairCM M*(packetExposure P a b d hd hg).real univ*(2*|t|^3/x^4) := by
  intro F
  let μ := packetExposure P a b d hd hg
  let ν := (guideCDF P d hd hg).measure
  have hν : ν univ=1 := guide_measure_unit P d hd hg
  letI : IsFiniteMeasure ν := ⟨by rw [hν]; norm_num⟩
  letI : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  letI : IsFiniteMeasure μ := by unfold μ packetExposure; infer_instance
  have h0 : ∀ᵐ y ∂ν, 0≤y := by
    have hge : ∀ᵐ y ∂ν, guideF P 0≤y := by
      rw [ae_iff]
      have hs : {y : ℝ | ¬ guideF P 0≤y} = Iio (guideF P 0) := by ext y; simp [not_le]
      rw [hs]
      exact guide_measure_open_below P d hd hg
    exact hge.mono fun y hy => (guide_edge_positive P d hd hg).le.trans hy
  have hxpo : ∀ᵐ r ∂exposureMeasure a b, r.1∈Ioc 0 a ∧ r.2∈Ioc 0 b :=
    exposure_support_inner a b
  have hC : ∀ᵐ q ∂μ, 0≤packetGap q := by
    unfold μ packetExposure
    apply (Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [hxpo] with r hr
      filter_upwards [h0] with y hy
      unfold packetGap
      linarith [hr.1.1,hr.2.1]
    · exact measurableSet_le measurable_const (by unfold packetGap; fun_prop)
  have hm : Measurable packetGap := by unfold packetGap; fun_prop
  let m := fun s (n : ℕ) => ∫ q, ((s+packetGap q)^n)⁻¹ ∂μ
  have hW (s : ℝ) (hs : 0<s) : F s=pairCM M*m s 1 := by
    have hi := measured_inv_moment_integrable μ packetGap hm hC s hs 1
    have he : 8*Real.pi*guideWorkJ P s a b = m s 1 := by
      unfold m μ packetExposure
      simp only [pow_one] at hi ⊢
      rw [static_guide_full_stieltjes P s a b d hs.le ha.le hb.le hd hg,
        integral_prod _ hi]
      simp only [packetGap]
      apply integral_congr_ae
      filter_upwards with q
      apply integral_congr_ae
      filter_upwards with y
      rw [show s+(y+q.1+q.2)=y+(s+q.1+q.2) by ring]
    rw [← he]
    unfold F pairCM
    field_simp [Real.pi_ne_zero]
    ring
  have hX : 0<x+t := by linarith [(abs_le.mp ht).1]
  have hD := (actual_guide_positive_gap_derivative_exact P M x a b d hx ha hb hd hg).deriv
  have hD2 := (actual_guide_positive_gap_second_derivative P M x a b d hx ha hb hd hg).deriv
  change deriv F x = -pairCM M*m x 2 at hD
  change deriv (deriv F) x = 2*pairCM M*m x 3 at hD2
  have H := measured_recip_taylor μ packetGap hm hC x t hx ht
  rw [hW (x+t) hX,hW x hx,hD,hD2]
  rw [show pairCM M*m (x+t) 1-pairCM M*m x 1-t*(-pairCM M*m x 2)-
      (t^2/2)*(2*pairCM M*m x 3) = pairCM M*(m (x+t) 1-m x 1+t*m x 2-t^2*m x 3) by ring,
      abs_mul,abs_of_pos (pairCM_pos M hM)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left H (pairCM_pos M hM).le

#print axioms actual_pair_narrow_pointwise_remainder
end
end SAQG.Full.Dynamics
