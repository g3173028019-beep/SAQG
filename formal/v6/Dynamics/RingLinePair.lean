import Dynamics.RingSqrtScalar
import Dynamics.RingTraceExposure

/-! One-dimensional Gaussian and Feynman-parameter calculus for a
physical finite axial mode, at arbitrary temporal probe and incoming
and outgoing spatial denominators. All frequency translations are
of absolutely integrable Lebesgue kernels. -/
noncomputable section
open MeasureTheory Set Filter
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance

def lineResolventSquare (d w : ℝ) : ℝ := ((w^2+d)^2)⁻¹

theorem lineResolventSquare_integrable (d : ℝ) (hd : 0 < d) :
    Integrable (lineResolventSquare d) := by
  let C := (min d 1)⁻¹^2
  have hmin : 0 < min d 1 := lt_min hd one_pos
  apply (integrable_inv_one_add_sq.const_mul C).mono'
  · unfold lineResolventSquare
    fun_prop
  · filter_upwards with w
    have h : min d 1*(1+w^2) ≤ w^2+d := by
      have H := mul_le_mul_of_nonneg_right (min_le_right d 1) (sq_nonneg w)
      linarith [min_le_left d 1]
    have H := inv_anti₀ (mul_pos hmin (by positivity : 0 < 1+w^2)) h
    have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ (w^2+d)⁻¹) H 2
    unfold lineResolventSquare C
    rw [Real.norm_of_nonneg (by positivity), ← inv_pow]
    rw [mul_inv,mul_pow] at h3
    have h4 : ((1+w^2)⁻¹)^2 ≤ (1+w^2)⁻¹ := by
      have H' : (1+w^2)⁻¹ ≤ 1 := by
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg w])
      nlinarith [mul_nonneg (show 0 ≤ (1+w^2)⁻¹ by positivity) (sub_nonneg.2 H')]
    exact h3.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))

private theorem laplace_resolvent_square (d : ℝ) (hd : 0 < d) :
    (∫ t, t*Real.exp (-(d*t)) ∂ringTime) = (d^2)⁻¹ := by
  have h : (∫ t in Ioi (0:ℝ), t^((2:ℝ)-1)*Real.exp (-(d*t))) =
      (1/d)^(2:ℝ)*Real.Gamma 2 :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=d) (by norm_num) hd
  have h2 : Real.Gamma (2:ℝ) = 1 := by
    simpa only [one_add_one_eq_two,Real.Gamma_one,mul_one] using (Real.Gamma_add_one (s:=1) one_ne_zero)
  simpa only [ringTime,show (2:ℝ)-1=1 by norm_num,Real.rpow_one,h2,
    mul_one,Real.rpow_two,one_div d,inv_pow] using h

set_option maxHeartbeats 500000 in
/-- Exact Bochner/Tonelli priority at fixed positive d, using the
Gaussian inner integral rather than an assigned rational tail. -/
theorem lineResolventSquare_laplace (d : ℝ) (hd : 0 < d) :
    (∫ w, lineResolventSquare d w) =
      Real.sqrt Real.pi * ∫ t, t^(1/2:ℝ)*Real.exp (-(d*t)) ∂ringTime := by
  let F := fun t w : ℝ => (t*Real.exp (-(d*t)))*Real.exp (-t*w^2)
  have hG (t : ℝ) (ht : 0 < t) :
      (∫ w, F t w) = Real.sqrt Real.pi*(t^(1/2:ℝ)*Real.exp (-(d*t))) := by
    unfold F
    rw [integral_const_mul,integral_gaussian,Real.sqrt_div Real.pi_pos.le,← Real.sqrt_eq_rpow]
    have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    have hR : t/Real.sqrt t = Real.sqrt t := (div_eq_iff hs).2 (Real.mul_self_sqrt ht.le).symm
    rw [show t*Real.exp (-(d*t))*(Real.sqrt Real.pi/Real.sqrt t) =
      (t/Real.sqrt t)*Real.sqrt Real.pi*Real.exp (-(d*t)) by ring,hR]
    ring
  have hI : Integrable (Function.uncurry F) (ringTime.prod volume) := by
    refine (integrable_prod_iff (show AEStronglyMeasurable (Function.uncurry F) (ringTime.prod volume)
      from by unfold Function.uncurry F; fun_prop)).2 ⟨?_,?_⟩
    · filter_upwards [ringTime_ae] with t ht
      change Integrable (fun w : ℝ => (t*Real.exp (-(d*t)))*Real.exp (-t*w^2))
      exact (integrable_exp_neg_mul_sq (b:=t) ht).const_mul (t*Real.exp (-(d*t)))
    · have hi := scaledGamma_integrable (3/2) d (by norm_num) hd
      rw [show (3/2:ℝ)-1=1/2 by norm_num] at hi
      refine (hi.const_mul (Real.sqrt Real.pi)).congr ?_
      filter_upwards [ringTime_ae] with t ht
      have hn (w : ℝ) : ‖F t w‖ = F t w := by unfold F; rw [Real.norm_of_nonneg (by positivity)]
      change Real.sqrt Real.pi*(t^(1/2:ℝ)*Real.exp (-(d*t))) = ∫ w, ‖F t w‖
      simp_rw [hn]
      exact (hG t ht).symm
  calc
    _ = ∫ w, ∫ t, F t w ∂ringTime := by
      apply integral_congr_ae
      filter_upwards with w
      have H := laplace_resolvent_square (w^2+d) (add_pos_of_nonneg_of_pos (sq_nonneg w) hd)
      unfold lineResolventSquare
      rw [← H]
      apply integral_congr_ae
      filter_upwards with t
      unfold F
      rw [mul_assoc,← Real.exp_add]
      congr 1
      apply congrArg Real.exp
      ring
    _ = ∫ t, ∫ w, F t w ∂volume ∂ringTime := (integral_integral_swap hI).symm
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ringTime_ae] with t ht
      exact hG t ht

theorem lineResolventSquare_exact (d : ℝ) (hd : 0 < d) :
    (∫ w, lineResolventSquare d w) = Real.pi/(2*d^(3/2:ℝ)) := by
  rw [lineResolventSquare_laplace d hd]
  have ha : (3/2:ℝ)-1=1/2 := by norm_num
  have HG : Real.Gamma (3/2:ℝ) = (1/2)*Real.sqrt Real.pi := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=3/2) (r:=d) (by norm_num) hd
  rw [ha,HG] at hi
  rw [show (∫ t, t^(1/2:ℝ)*Real.exp (-(d*t)) ∂ringTime) =
      (1/d)^(3/2:ℝ)*((1/2)*Real.sqrt Real.pi) from hi, one_div d,Real.inv_rpow hd.le]
  field_simp
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

def linePairDenominator (A B p u : ℝ) : ℝ :=
  mix u A B+parameterFraction u*p^2

def linePairBody (A B p w : ℝ) : ℝ :=
  (w^2+A)⁻¹*((w+p)^2+B)⁻¹

theorem linePairDenominator_pos (A B p u : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hu : u ∈ Icc (0:ℝ) 1) : 0 < linePairDenominator A B p u := by
  unfold linePairDenominator parameterFraction
  exact add_pos_of_pos_of_nonneg (mix_pos _ _ _ ha hb hu)
    (mul_nonneg (mul_nonneg hu.1 (sub_nonneg.2 hu.2)) (sq_nonneg _))

theorem line_pair_feynman (A B p : ℝ) (ha : 0 < A) (hb : 0 < B) :
    (∫ w, linePairBody A B p w) =
      (Real.pi/2)*∫ u in (0:ℝ)..1, ((linePairDenominator A B p u)^(3/2:ℝ))⁻¹ := by
  let U := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  let F := fun q : ℝ×ℝ => ((mix q.2 (q.1^2+A) ((q.1+p)^2+B))^2)⁻¹
  let d := min A B
  have hd : 0 < d := lt_min ha hb
  let C := 2+2*p^2/d
  have hC : 1 ≤ C := by unfold C; linarith [show 0 ≤ 2*p^2/d by positivity]
  have hCc : 0 < C := by linarith
  have hw : Integrable (fun q : ℝ×ℝ => C^2*lineResolventSquare d q.1) (volume.prod U) := by
    have hU : Integrable (fun _ : ℝ => (1:ℝ)) U := integrable_const _
    simpa only [mul_one] using ((lineResolventSquare_integrable d hd).const_mul (C^2)).mul_prod hU
  have hF : Integrable F (volume.prod U) := by
    refine hw.mono' (by unfold F mix; fun_prop) ?_
    have hU : ∀ᵐ u ∂U, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    have hAE : ∀ᵐ q : ℝ×ℝ ∂(volume : Measure ℝ).prod U, q.2 ∈ Ioc (0:ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd
        (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1)))).2 (ae_of_all _ (fun _ => hU))
    filter_upwards [hAE] with q hu
    have hu' : q.2 ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
    have hA : 0 < q.1^2+A := add_pos_of_nonneg_of_pos (sq_nonneg _) ha
    have hB : 0 < (q.1+p)^2+B := add_pos_of_nonneg_of_pos (sq_nonneg _) hb
    have h0 : 0 < q.1^2+d := add_pos_of_nonneg_of_pos (sq_nonneg _) hd
    have h0' : 0 < (q.1+p)^2+d := add_pos_of_nonneg_of_pos (sq_nonneg _) hd
    have hb1 : (q.1^2+d)/C ≤ q.1^2+A :=
      (div_le_self h0.le hC).trans (add_le_add_right (min_le_left A B) _)
    have hb2 : (q.1^2+d)/C ≤ (q.1+p)^2+B := by
      apply (div_le_iff₀ hCc).2
      have H0 : q.1^2+d ≤ 2*((q.1+p)^2+d)+2*p^2 := by
        nlinarith [sq_nonneg (q.1+2*p)]
      have H1 : 2*p^2 ≤ (2*p^2/d)*((q.1+p)^2+d) := by
        calc
          _ = (2*p^2/d)*d := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (q.1+p)]) (by positivity)
      have H2 : 2*((q.1+p)^2+d)+2*p^2 ≤ C*((q.1+p)^2+d) := by
        unfold C
        rw [add_mul]
        linarith
      exact (H0.trans H2).trans (by
        rw [mul_comm ((q.1+p)^2+B) C]
        exact mul_le_mul_of_nonneg_left (add_le_add_right (min_le_right A B) _) hCc.le)
    have hm : (q.1^2+d)/C ≤ mix q.2 (q.1^2+A) ((q.1+p)^2+B) := by
      have H1 := mul_nonneg (sub_nonneg.2 hu'.2) (sub_nonneg.2 hb1)
      have H2 := mul_nonneg hu'.1 (sub_nonneg.2 hb2)
      unfold mix
      nlinarith
    have hm' := mix_pos _ _ _ hA hB hu'
    have hInv := inv_anti₀ (div_pos h0 hCc) hm
    unfold F lineResolventSquare
    rw [Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _)),← inv_pow]
    rw [inv_div,div_eq_mul_inv] at hInv
    simpa only [mul_pow, inv_pow] using pow_le_pow_left₀ (inv_nonneg.2 hm'.le) hInv 2
  calc
    _ = ∫ w, ∫ u, F (w,u) ∂U := by
      apply integral_congr_ae
      filter_upwards with w
      change linePairBody A B p w = ∫ u in Ioc (0:ℝ) 1, F (w,u)
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact feynman_parameter _ _ (add_pos_of_nonneg_of_pos (sq_nonneg _) ha)
        (add_pos_of_nonneg_of_pos (sq_nonneg _) hb)
    _ = ∫ q, F q ∂volume.prod U := (integral_prod _ hF).symm
    _ = ∫ u, ∫ w, F (w,u) ∂volume ∂U := integral_prod_symm _ hF
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))]
        with u hu
      let e := linePairDenominator A B p u
      have he : 0 < e := linePairDenominator_pos A B p u ha hb ⟨hu.1.le,hu.2⟩
      have h (w : ℝ) : F (w,u) = lineResolventSquare e (w+u*p) := by
        unfold F lineResolventSquare e linePairDenominator mix parameterFraction
        dsimp only
        congr 2
        ring
      simp_rw [h]
      rw [integral_add_right_eq_self (lineResolventSquare e) (u*p),lineResolventSquare_exact e he]
      ring

#print axioms lineResolventSquare_exact
#print axioms line_pair_feynman
end SAQG.Full.Dynamics
