import Dynamics.RingKineticRapidity

/-! Original finite-circumference rest-work image for one massive
four-trace exponential term. This is the t⁻² integral in len:limits,
not the weak-load t⁰ image or the log derivative K₀ response. -/
noncomputable section
open Set Filter MeasureTheory
namespace SAQG.Full.Dynamics

private theorem KOne_reflect (z : ℝ) :
    (∫ u : ℝ, Real.exp (-u)*Real.exp (-z*Real.cosh u)) =
      2*windingKOrder 1 z := by
  let F := fun u : ℝ => Real.exp u*Real.exp (-z*Real.cosh u)
  have h := Measure.integral_comp_mul_left F (-1)
  norm_num [neg_one_mul] at h
  change (∫ u : ℝ, Real.exp (-u)*Real.exp (-z*Real.cosh u)) =
    2*((1/2)*∫ u : ℝ, Real.exp ((↑(1:ℕ):ℝ)*u)*Real.exp (-z*Real.cosh u))
  simp only [Nat.cast_one,one_mul,← mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num]
  simpa only [F,Real.cosh_neg] using h

theorem originalMassiveImage_KOne (m d : ℝ) (hm : 0 < m) (hd : 0 < d) :
    (∫ t, t⁻¹^2*Real.exp (-(m^2)*t-d^2/(4*t)) ∂ringTime) =
      (4*m/d)*windingKOrder 1 (m*d) := by
  let b := d/(2*m)
  let F := fun t : ℝ => t⁻¹^2*Real.exp (-(m^2)*t-d^2/(4*t))
  let G := fun u : ℝ => Real.exp (-u)*Real.exp (-(m*d)*Real.cosh u)
  have hb : 0 < b := by unfold b; positivity
  have hc : m^2*b = m*d/2 := by unfold b; field_simp [hm.ne']
  have hd' : d^2/(4*b) = m*d/2 := by unfold b; field_simp [hm.ne',hd.ne']; ring
  change (∫ t, F t ∂ringTime) = _
  calc
    _ = b * ∫ t in Ioi 0, F (b*t) := by
      simpa only [ringTime,smul_eq_mul,mul_zero] using (integral_comp_mul_left_Ioi' F 0 hb).symm
    _ = b⁻¹ * ∫ t in Ioi 0, t⁻¹*G (Real.log t) := by
      rw [← integral_const_mul,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      have he : -(m^2)*(b*t)-d^2/(4*(b*t)) = -(m*d)*Real.cosh (Real.log t) := by
        rw [Real.cosh_eq,Real.exp_neg,Real.exp_log ht']
        rw [show d^2/(4*(b*t)) = (d^2/(4*b))/t by ring,
          show -(m^2)*(b*t) = -(m^2*b)*t by ring,hc,hd']
        ring
      change b*((b*t)⁻¹^2*Real.exp (-(m^2)*(b*t)-d^2/(4*(b*t)))) =
        b⁻¹*(t⁻¹*(Real.exp (-Real.log t)*Real.exp (-(m*d)*Real.cosh (Real.log t))))
      rw [he,Real.exp_neg,Real.exp_log ht']
      field_simp [hb.ne',ht'.ne']
    _ = b⁻¹ * ∫ u : ℝ, G u := by
      rw [show (∫ t in Ioi 0, t⁻¹*G (Real.log t)) = ∫ u, G u by
        simpa only [smul_eq_mul] using integral_comp_log_Ioi_zero G]
    _ = _ := by
      rw [show (∫ u : ℝ, G u) = 2*windingKOrder 1 (m*d) from KOne_reflect (m*d)]
      unfold b
      field_simp [hd.ne',hm.ne']; ring

private theorem longCircle_cosh_sq_ge (u : ℝ) : u^2/2 ≤ Real.cosh u := by
  have H := (Real.hasSum_cosh u).summable.sum_le_tsum {1} (fun n _ => by
    exact div_nonneg (by rw [pow_mul]; positivity) (by positivity))
  rw [(Real.hasSum_cosh u).tsum_eq] at H
  norm_num at H ⊢
  exact H

private theorem KOne_integrable (z : ℝ) (hz : 0 < z) :
    Integrable (fun u : ℝ => Real.exp u*Real.exp (-z*Real.cosh u)) := by
  apply ((integrable_exp_neg_mul_sq (b:=z/4) (by positivity)).const_mul (Real.exp (1/z))).mono'
    (show Continuous (fun u : ℝ => Real.exp u*Real.exp (-z*Real.cosh u)) by fun_prop).aestronglyMeasurable
  exact Eventually.of_forall fun u => by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp u*Real.exp (-z*Real.cosh u)),
      ← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.2
    have hu : u ≤ (z/4)*u^2+1/z := by
      have he : (z*u-2)^2/(4*z) = (z/4)*u^2-u+1/z := by field_simp [hz.ne']; ring
      linarith [he,show 0 ≤ (z*u-2)^2/(4*z) by positivity]
    have hcosh := longCircle_cosh_sq_ge u
    nlinarith [mul_nonneg hz.le (sub_nonneg.2 hcosh)]

theorem windingKOne_ratio_decay (z z' : ℝ) (hz : 0 < z) (hle : z ≤ z') :
    windingKOrder 1 z' ≤ Real.exp (-(z'-z))*windingKOrder 1 z := by
  unfold windingKOrder
  simp only [Nat.cast_one,one_mul]
  rw [mul_left_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← integral_const_mul]
  apply integral_mono (KOne_integrable z' (hz.trans_le hle)) ((KOne_integrable z hz).const_mul _)
  intro u
  change Real.exp u*Real.exp (-z'*Real.cosh u) ≤
    Real.exp (-(z'-z))*(Real.exp u*Real.exp (-z*Real.cosh u))
  rw [mul_left_comm (Real.exp (-(z'-z))),← Real.exp_add (-(z'-z)) (-z*Real.cosh u)]
  have he : -z'*Real.cosh u ≤ -(z'-z)+-z*Real.cosh u := by
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 (Real.one_le_cosh u))]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 he) (Real.exp_pos _).le

#print axioms originalMassiveImage_KOne
#print axioms windingKOne_ratio_decay
end SAQG.Full.Dynamics
