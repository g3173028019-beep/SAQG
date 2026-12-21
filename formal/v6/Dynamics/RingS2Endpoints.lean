import Dynamics.RingS2Series
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The source's short-side ratio limit 1/8. Use dominated convergence
on the exact rapidly convergent hyperbolic marginal, equivalently to
the source's winding Riemann sum. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SAQG.Full.Dynamics.RingS2
set_option maxHeartbeats 600000

private theorem scaledH_bound : ∃ C > 0, ∀ t > 0, t^3*H t ≤ C := by
  let K := 2/(1-Real.exp (-1))^3
  have hK : 0 < K := by
    unfold K
    exact div_pos (by norm_num) (pow_pos (sub_pos.2
      (Real.exp_lt_one_iff.2 (by norm_num))) _)
  let C := 2*Real.cosh 1+27*K
  refine ⟨C,by unfold C; positivity [Real.cosh_pos 1],?_⟩
  intro t ht
  by_cases hl : 1 ≤ t
  · have ha : t/3 ≤ Real.exp (t/3) := by linarith [Real.add_one_le_exp (t/3)]
    have hA := mul_le_mul_of_nonneg_right ha (Real.exp_pos (-t/3)).le
    rw [← Real.exp_add,show t/3+-t/3=0 by ring,Real.exp_zero] at hA
    have hB : t*Real.exp (-t/3) ≤ 3 := by linarith
    have hP := pow_le_pow_left₀ (show 0 ≤ t*Real.exp (-t/3) by positivity) hB 3
    have he : (t*Real.exp (-t/3))^3=t^3*Real.exp (-t) := by
      rw [mul_pow,← Real.exp_natCast_mul]
      congr 2
      norm_num
      ring
    rw [he] at hP
    calc
      _ ≤ t^3*(K*Real.exp (-t)) := mul_le_mul_of_nonneg_left (H_exp_upper 1 t one_pos hl) (by positivity)
      _ = K*(t^3*Real.exp (-t)) := by ring
      _ ≤ K*3^3 := mul_le_mul_of_nonneg_left hP hK.le
      _ ≤ C := by unfold C; linarith [Real.cosh_pos 1]
  · have hs := Real.self_le_sinh_iff.2 (show 0 ≤ t/2 by positivity)
    have hs' : 0 < Real.sinh (t/2) := Real.sinh_pos_iff.2 (by positivity)
    have hc : Real.cosh (t/2) ≤ Real.cosh (1:ℝ) := Real.cosh_le_cosh.2 (by rw [abs_of_nonneg (show 0 ≤ t/2 by positivity),abs_one]; linarith)
    unfold H
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) (pow_pos hs' 3))).2
    have hp := pow_le_pow_left₀ (show 0 ≤ t/2 by positivity) hs 3
    have hq := mul_le_mul_of_nonneg_left hc (show 0 ≤ t^3 by positivity)
    have hJ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 8*Real.cosh 1 by positivity [Real.cosh_pos 1])
    have hz := mul_nonneg (show 0 ≤ 27*K by positivity) (show 0 ≤ 4*Real.sinh (t/2)^3 by positivity)
    unfold C
    nlinarith

private theorem scaledH_atZero :
    Tendsto (fun t => t^3*H t) (𝓝[>] (0:ℝ)) (𝓝 2) := by
  have hs : Tendsto (fun u : ℝ => Real.sinh u/u) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [zero_add,Real.sinh_zero,sub_zero,Real.cosh_zero,smul_eq_mul,mul_comm,
      div_eq_mul_inv] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hhalf : Tendsto (fun t : ℝ => t/2) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, ?_⟩
    · have hc : Tendsto (fun t : ℝ => t/2) (𝓝 (0:ℝ)) (𝓝 ((0:ℝ)/2)) :=
        (continuousAt_id.div_const (2:ℝ)).tendsto
      simpa using hc.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact show 0 < t/2 by positivity
  have hs₂ := hs.comp hhalf
  have hc₂ := (Real.continuous_cosh.continuousAt.tendsto.comp
    (hhalf.mono_right nhdsWithin_le_nhds))
  have ht := (hc₂.const_mul 2).div (hs₂.pow 3) (by norm_num)
  simp only [Real.cosh_zero, mul_one,one_pow,div_one] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hp := (Real.sinh_pos_iff.2 (show 0 < t/2 by positivity)).ne'
  change (2*Real.cosh (t/2))/(Real.sinh (t/2)/(t/2))^3 = t^3*H t
  unfold H
  field_simp [ht.ne',hp]
  ring

private def f (y : ℝ) : ℝ := ((Real.cosh y)^3)⁻¹

private theorem f_pos (y : ℝ) : 0 < f y := inv_pos.2 (pow_pos (Real.cosh_pos y) _)

private theorem f_integrable : Integrable f := by
  have hc : Continuous f := (Real.continuous_cosh.pow 3).inv₀ (fun y => pow_ne_zero _ (Real.cosh_pos y).ne')
  apply (integrable_inv_one_add_sq.const_mul 3).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (f_pos y).le]
    have h1 := Real.one_le_cosh y
    have h2 := cosh_lower_sq y
    have h3 : Real.cosh y ≤ Real.cosh y^3 := by
      have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h1 2)
        (Real.cosh_pos y).le
      nlinarith
    unfold f
    rw [← div_eq_mul_inv,← one_div]
    apply (div_le_div_iff₀ (pow_pos (Real.cosh_pos _) _) (by positivity)).2
    linarith

private theorem f_integral_pos : 0 < ∫ y, f y := by
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun y => (f_pos y).le) f_integrable).2
  have he : Function.support f = univ := by ext y; simp [(f_pos y).ne']
  simp [he]

theorem S2_scaled_atZero :
    Tendsto (fun r => r^3*S2 r) (𝓝[>] (0:ℝ)) (𝓝 (∫ y, f y)) := by
  obtain ⟨C,hC,hB⟩ := scaledH_bound
  let G := fun (r y : ℝ) => (r*Real.cosh y)^3*H (r*Real.cosh y)*f y
  have hGe (r y : ℝ) : G r y = r^3*H (r*Real.cosh y) := by
    unfold G f
    field_simp [(Real.cosh_pos y).ne']
  have he (r : ℝ) (hr : 0 < r) : r^3*S2 r = (1/2)*∫ y, G r y := by
    rw [S2_marginal r hr,mul_left_comm]; simp_rw [hGe,integral_const_mul]
  have hD : Tendsto (fun r => ∫ y, G r y) (𝓝[>] (0:ℝ)) (𝓝 (∫ y, 2*f y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => C*f y) ?_ ?_ (f_integrable.const_mul C) ?_
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hp (y : ℝ) : 0 < r * Real.cosh y := mul_pos hr (Real.cosh_pos y)
      have hC : Continuous (fun y => r*Real.cosh y/2) := (Real.continuous_cosh.const_mul r).div_const 2
      have hc : Continuous (fun y => H (r*Real.cosh y)) :=
        (Real.continuous_cosh.comp hC).div (((Real.continuous_sinh.comp hC).pow 3).const_mul 4)
          (fun y => mul_ne_zero (by norm_num) (pow_ne_zero _
            (Real.sinh_pos_iff.2 (show 0 < r*Real.cosh y/2 by linarith [hp y])).ne'))
      rw [show G r = (fun y => r^3*H (r*Real.cosh y)) from funext (hGe r)]
      exact (hc.const_mul _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact Eventually.of_forall fun y => by
        have hp : 0 < r * Real.cosh y := mul_pos hr (Real.cosh_pos y)
        rw [Real.norm_of_nonneg (by unfold G; positivity [H_pos hp,f_pos y])]
        exact mul_le_mul_of_nonneg_right (hB _ hp) (f_pos y).le
    · exact Eventually.of_forall fun y => by
        have hArg : Tendsto (fun r : ℝ => r*Real.cosh y) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
          apply tendsto_nhdsWithin_iff.2
          refine ⟨?_,?_⟩
          · have hc : Tendsto (fun r : ℝ => r*Real.cosh y) (𝓝 (0:ℝ)) (𝓝 ((0:ℝ)*Real.cosh y)) :=
              (continuousAt_id.mul_const _).tendsto
            simpa using hc.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
          · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
            exact mul_pos hr (Real.cosh_pos y)
        exact (scaledH_atZero.comp hArg).mul_const (f y)
  have H := hD.const_mul (1/2:ℝ)
  rw [integral_const_mul,← mul_assoc,show (1/2:ℝ)*2=1 by norm_num,one_mul] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (he r hr).symm

theorem ratio_atZero : Tendsto ratio (𝓝[>] (0:ℝ)) (𝓝 (1/8)) := by
  have h2 : Tendsto (fun r : ℝ => 2*r) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · have hc : Tendsto (fun r : ℝ => 2*r) (𝓝 (0:ℝ)) (𝓝 ((2:ℝ)*0)) :=
        (continuousAt_id.const_mul _).tendsto
      simpa using hc.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact show 0 < 2*r by positivity
  have ht := (((S2_scaled_atZero.comp h2).div S2_scaled_atZero f_integral_pos.ne')).const_mul (1/8:ℝ)
  rw [div_self f_integral_pos.ne',mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  change (1/8)*(((2*r)^3*S2 (2*r))/(r^3*S2 r)) = S2 (2*r)/S2 r
  field_simp [hr.ne', (S2_pos r hr).ne']
  ring

#print axioms S2_scaled_atZero
#print axioms ratio_atZero
end SAQG.Full.Dynamics.RingS2
