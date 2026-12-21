import Dynamics.MovingShearWatsonModel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace SAQG.Full.Dynamics.Section30.Watson

theorem damped_norm_on_positive (b : ℂ) (p : ℝ) (x : ℝ) (hx : 0<x) :
    ‖dampedPower b p x‖ = x^p*Real.exp (-b.re*x) := by
  simp [dampedPower,norm_mul,Complex.norm_exp,abs_of_nonneg (Real.rpow_nonneg hx.le p),
    Complex.mul_re]

theorem damped_power_integrable (b : ℂ) (hb : 0<b.re) (p : ℝ) (hp : -1<p) :
    IntegrableOn (dampedPower b p) (Ioi 0) := by
  have hm : AEStronglyMeasurable (dampedPower b p) (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun x hx =>
      (damped_power_hasDerivAt b p x hx).continuousAt.continuousWithinAt) measurableSet_Ioi
  apply (integrable_norm_iff hm).mp
  have h : IntegrableOn (fun x : ℝ => x^p*Real.exp (-b.re*x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) hp zero_lt_one hb
  exact h.congr_fun (fun x hx => (damped_norm_on_positive b p x hx).symm) measurableSet_Ioi

theorem damped_power_tendsto_top (b : ℂ) (hb : 0<b.re) (p : ℝ) :
    Tendsto (dampedPower b p) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p b.re hb).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (damped_norm_on_positive b p x hx).symm

theorem damped_power_tendsto_zero (b : ℂ) (p : ℝ) (hp : 0<p) :
    Tendsto (dampedPower b p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hR := Real.continuous_rpow_const hp.le
  have hC : Continuous (dampedPower b p) := by
    unfold dampedPower
    exact (Complex.continuous_ofReal.comp hR).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hz : dampedPower b p 0=0 := by simp [dampedPower,Real.zero_rpow hp.ne']
  rw [← hz]
  exact hC.continuousAt.continuousWithinAt

theorem damped_general_half_moment (b : ℂ) (hb : 0<b.re) (n : ℕ) :
    (∫ x in Ioi (0:ℝ), dampedPower b ((n:ℝ)-1/2) x) =
      (∏ j ∈ Finset.range n, ((j:ℂ)+1/2))*b⁻¹^n*((Real.pi:ℂ)/b)^(1/2:ℂ) := by
  induction n with
  | zero =>
      simp only [Nat.cast_zero,zero_sub,Finset.prod_range_zero,pow_zero,mul_one,one_mul]
      rw [show -(1/2:ℝ)= -1/2 by ring]
      exact damped_half_gaussian b hb
  | succ n ih =>
      have bn : b≠0 := fun bz => by simp [bz] at hb
      have ha : 0<(n:ℝ)+1/2 := by positivity
      have hr := damped_model_recurrence
        (damped_power_integrable b hb ((n:ℝ)+1/2) (by linarith))
        (damped_power_integrable b hb ((n:ℝ)+1/2-1) (by linarith))
        (damped_power_tendsto_zero b _ ha) (damped_power_tendsto_top b hb _)
      rw [show (n:ℝ)+1/2-1=(n:ℝ)-1/2 by ring, ih] at hr
      have ho : (∫ x in Ioi (0:ℝ), dampedPower b ((n:ℝ)+1/2) x) =
        b⁻¹*(((n:ℂ)+1/2)*((∏ j ∈ Finset.range n, ((j:ℂ)+1/2))*b⁻¹^n*
          ((Real.pi:ℂ)/b)^(1/2:ℂ))) := by
        apply mul_left_cancel₀ bn
        simpa [← mul_assoc,bn] using hr
      rw [Nat.cast_succ,show (n:ℝ)+1-1/2=(n:ℝ)+1/2 by ring,ho,Finset.prod_range_succ]
      ring

#print axioms damped_power_integrable
#print axioms damped_power_tendsto_top
#print axioms damped_power_tendsto_zero
#print axioms damped_general_half_moment
end SAQG.Full.Dynamics.Section30.Watson
