import Dynamics.ComplianceRigid
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The literal two positive rectangular Laplace densities of §20.
Fubini is justified on the original physical rectangle and positive
proper-time product; the endpoint cancellation is inside each
positive interval mass, not a difference of divergent integrals. -/
noncomputable section
open Set Filter Topology MeasureTheory
open SAQG.Full.Dynamics
namespace SAQG.Full.Dynamics.ComplianceCone

def rectangleHeatWindow (a t : ℝ) : ℝ := (1-Real.exp (-(a*t)))/t

private theorem rectangleHeatWindow_exact (a t : ℝ) (ha : 0≤a) (ht : 0<t) :
    (∫ u in Ioc (0:ℝ) a, Real.exp (-(u*t)))=rectangleHeatWindow a t := by
  let F := fun u : ℝ => -Real.exp (-(u*t))/t
  have hD (u : ℝ) : HasDerivAt F (Real.exp (-(u*t))) u := by
    have H := (((Real.hasDerivAt_exp (-(u*t))).comp u
      (((hasDerivAt_id u).mul_const t).neg)).neg).div_const t
    convert H using 1
    · funext v
      rfl
    · simp only [one_mul]
      field_simp [ht.ne'] <;> ring
  rw [← intervalIntegral.integral_of_le ha]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u)
    (show IntervalIntegrable (fun u : ℝ => Real.exp (-(u*t))) volume 0 a from
      (show Continuous (fun u : ℝ => Real.exp (-(u*t))) by fun_prop).intervalIntegrable 0 a)]
  unfold F rectangleHeatWindow
  simp only [zero_mul,neg_zero,Real.exp_zero]
  ring

theorem rectangleHeatWindow_positive (a t : ℝ) (ha : 0<a) (ht : 0<t) :
    0<rectangleHeatWindow a t := by
  have hE := Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos ha ht))
  exact div_pos (sub_pos.2 hE) ht

private theorem gammaTime_integrable (n : ℕ) (r : ℝ) (hr : 0<r) :
    IntegrableOn (fun t : ℝ => t^n*Real.exp (-(r*t))) (Ioi 0) := by
  have H : IntegrableOn (fun x : ℝ => Real.exp (-x)*x^n) (Ioi 0) := by
    simpa only [add_sub_cancel_right,Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s:=(n:ℝ)+1) (by positivity)
  have H' := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => Real.exp (-x)*x^n) 0 (a:=r) hr).2 (by simpa using H)
  have hR : (r^n)⁻¹*r^n=1 := inv_mul_cancel₀ (pow_ne_zero _ hr.ne')
  have he : (fun t : ℝ => t^n*Real.exp (-(r*t)))=
      (fun t : ℝ => (r^n)⁻¹*(Real.exp (-(r*t))*(r*t)^n)) := by
    funext t
    simp only [mul_pow]
    rw [show (r^n)⁻¹*(Real.exp (-(r*t))*(r^n*t^n))=
      ((r^n)⁻¹*r^n)*(t^n*Real.exp (-(r*t))) by ring,hR,one_mul]
  change Integrable (fun t : ℝ => t^n*Real.exp (-(r*t))) (volume.restrict (Ioi 0))
  rw [he]
  exact H'.const_mul ((r^n)⁻¹)

private theorem gammaTime_exact (n : ℕ) (r : ℝ) (hr : 0<r) :
    (∫ t : ℝ in Ioi 0, t^n*Real.exp (-(r*t)))=(Nat.factorial n:ℝ)*(r^(n+1))⁻¹ := by
  have E := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(n:ℝ)+1) (r:=r)
    (by positivity) hr
  simp only [add_sub_cancel_right,Real.rpow_natCast,Real.Gamma_nat_eq_factorial] at E
  rw [show (n:ℝ)+1=((n+1:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast,one_div,inv_pow,mul_comm] at E
  exact E

theorem original_rectangle_positive_laplace (a b s : ℝ) (ha : 0≤a) (hb : 0≤b) (hs : 0<s)
    (n : ℕ) :
    (Nat.factorial n:ℝ)*moment (exposureMeasure a b) (fun q => q.1+q.2) s (n+1) =
      ∫ t : ℝ in Ioi 0, t^n*Real.exp (-(s*t))*rectangleHeatWindow a t*rectangleHeatWindow b t := by
  let μ := exposureMeasure a b
  let τ := volume.restrict (Ioi (0:ℝ))
  let G := fun p : (ℝ×ℝ)×ℝ => p.2^n*Real.exp (-((s+(p.1.1+p.1.2))*p.2))
  let _ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hDom : Integrable (fun p : (ℝ×ℝ)×ℝ => p.2^n*Real.exp (-(s*p.2))) (μ.prod τ) := by
    simpa only [one_smul] using (integrable_const (1:ℝ) (μ:=μ)).smul_prod (gammaTime_integrable n s hs)
  have hG : Integrable G (μ.prod τ) := by
    refine hDom.mono' ((show Measurable G by unfold G; fun_prop).aestronglyMeasurable) ?_
    apply (Measure.ae_prod_iff_ae_ae (μ:=μ) (ν:=τ) ?_).2
    · filter_upwards [exposure_support_inner a b] with q hq
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have ht' : 0<t := ht
      have hL : s≤s+(q.1+q.2) := by linarith [hq.1.1,hq.2.1]
      unfold G
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht'.le _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        have K := mul_le_mul_of_nonneg_right hL ht'.le
        linarith)) (pow_nonneg ht'.le _)
    · exact measurableSet_le (by unfold G; fun_prop) (by fun_prop)
  have e₁ : (∫ q, ∫ t, G (q,t) ∂τ ∂μ)=
      (Nat.factorial n:ℝ)*moment μ (fun q => q.1+q.2) s (n+1) := by
    unfold moment
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [exposure_support_inner a b] with q hq
    exact gammaTime_exact n (s+(q.1+q.2)) (by linarith [hq.1.1,hq.2.1])
  have e₂ : (∫ t, ∫ q, G (q,t) ∂μ ∂τ)=
      ∫ t, t^n*Real.exp (-(s*t))*rectangleHeatWindow a t*rectangleHeatWindow b t ∂τ := by
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht' : 0<t := ht
    have hp (q : ℝ×ℝ) :
      G (q,t) = (t^n*Real.exp (-(s*t)))*(Real.exp (-(q.1*t))*Real.exp (-(q.2*t))) := by
      unfold G
      rw [show -((s+(q.1+q.2))*t)=-(s*t)+(-(q.1*t)+ -(q.2*t)) by ring,
        Real.exp_add,Real.exp_add]
      ring
    simp_rw [hp]
    rw [integral_const_mul]
    unfold μ exposureMeasure
    rw [integral_prod_mul (fun u : ℝ => Real.exp (-(u*t))) (fun v : ℝ => Real.exp (-(v*t))),
      rectangleHeatWindow_exact a t ha ht',rectangleHeatWindow_exact b t hb ht']
    ring
  calc
    _ = ∫ q, ∫ t, G (q,t) ∂τ ∂μ := e₁.symm
    _ = ∫ p, G p ∂μ.prod τ := (integral_prod _ hG).symm
    _ = ∫ t, ∫ q, G (q,t) ∂μ ∂τ := integral_prod_symm _ hG
    _ = _ := e₂

theorem actual_matched_laplace_densities (a b s : ℝ) (ha : 0<a) (hb : 0<b) (hs : 0<s) :
    rectangleCompliance a b s =
      (∫ t : ℝ in Ioi 0, (Real.exp (-(s*t))*(1-Real.exp (-(a*t)))*(1-Real.exp (-(b*t))))/t^2) ∧
    -deriv (rectangleCompliance a b) s =
      (∫ t : ℝ in Ioi 0, (Real.exp (-(s*t))*(1-Real.exp (-(a*t)))*(1-Real.exp (-(b*t))))/t) := by
  let μ := exposureMeasure a b
  let C := fun q : ℝ×ℝ => q.1+q.2
  let _ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hC : Measurable C := by unfold C; fun_prop
  have hC₀ : ∀ᵐ q ∂μ, 0≤C q := by
    filter_upwards [exposure_support_inner a b] with q hq
    unfold C; linarith [hq.1.1,hq.2.1]
  have hD := (moment_hasDeriv μ C hC hC₀ s hs 0).deriv
  have hD' : -deriv (rectangleCompliance a b) s=moment μ C s 2 := by
    unfold rectangleCompliance
    change -deriv (fun x => moment μ C x 1) s=_
    rw [hD]
    simp
  constructor
  · unfold rectangleCompliance
    have H := original_rectangle_positive_laplace a b s ha.le hb.le hs 0
    simp only [Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero] at H
    rw [H]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0<t := ht
    unfold rectangleHeatWindow
    field_simp [ht'.ne'] <;> ring
  · rw [hD']
    have H := original_rectangle_positive_laplace a b s ha.le hb.le hs 1
    simp only [Nat.factorial_one,Nat.cast_one,pow_one,one_mul] at H
    rw [H]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0<t := ht
    unfold rectangleHeatWindow
    field_simp [ht'.ne'] <;> ring

#print axioms original_rectangle_positive_laplace
#print axioms actual_matched_laplace_densities
end SAQG.Full.Dynamics.ComplianceCone
