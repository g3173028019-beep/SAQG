import Dynamics.RingPressure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Positive defect Laplace formula for a massive square root.
Derive the endpoint control and normalization by Tonelli and Γ(1/2),
before subtraction across the four signed populations. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance

def sqrtLaplaceBody (z t : ℝ) : ℝ :=
  t^(-(3/2):ℝ)*(1-Real.exp (-z*t))

theorem scaledGamma_integrable (α z : ℝ) (hα : 0 < α) (hz : 0 < z) :
    Integrable (fun t : ℝ => t^(α-1)*Real.exp (-(z*t))) ringTime := by
  let f : ℝ → ℝ := fun s => Real.exp (-s)*s^(α-1)
  have hi := (integrableOn_Ioi_comp_mul_left_iff f 0 hz).2
    (by simpa only [mul_zero,f] using (Real.GammaIntegral_convergent hα))
  change Integrable (fun t : ℝ => f (z*t)) ringTime at hi
  apply (hi.const_mul (z^(α-1))⁻¹).congr
  filter_upwards [ringTime_ae] with t ht
  unfold f
  rw [Real.mul_rpow hz.le ht.le]
  have hp := (Real.rpow_pos_of_pos hz (α-1)).ne'
  field_simp

private theorem gamma_half_integral (z : ℝ) (hz : 0 < z) :
    (∫ t, t^(-(1/2):ℝ)*Real.exp (-(z*t)) ∂ringTime) =
      Real.sqrt Real.pi * z^(-(1/2):ℝ) := by
  have h : (∫ t : ℝ in Ioi 0, t^((1/2:ℝ)-1)*Real.exp (-(z*t))) =
      (1/z)^(1/2:ℝ)*Real.Gamma (1/2) :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(1/2:ℝ)) (r:=z) (by norm_num) hz
  rw [show (1/2:ℝ)-1 = -(1/2) by norm_num,Real.Gamma_one_half_eq,one_div z,
    Real.inv_rpow hz.le,← Real.rpow_neg hz.le,mul_comm _ (Real.sqrt Real.pi)] at h
  exact h

private theorem exp_on_exposure (z t : ℝ) (hz : 0 ≤ z) (ht : 0 < t) :
    (∫ u in Ioc 0 z, Real.exp (-(u*t))) = (1-Real.exp (-(z*t)))/t := by
  let F : ℝ → ℝ := fun u => -Real.exp (-(u*t))/t
  have hd (u : ℝ) : HasDerivAt F (Real.exp (-(u*t))) u := by
    have hu : HasDerivAt (fun u : ℝ => -(u*t)) (-t) u := by
      change HasDerivAt (-(fun u : ℝ => id u*t)) (-t) u
      simpa only [one_mul] using ((hasDerivAt_id u).mul_const t).neg
    unfold F
    convert (hu.exp.neg.div_const t) using 1
    field_simp
  have hw : Continuous (fun u : ℝ => Real.exp (-(u*t))) := by fun_prop
  rw [← intervalIntegral.integral_of_le hz,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hw.intervalIntegrable 0 z)]
  unfold F
  simp only [zero_mul,neg_zero,Real.exp_zero]
  ring

private theorem sqrtLaplace_lintegral (z : ℝ) (hz : 0 < z) :
    (∫⁻ t, ENNReal.ofReal (sqrtLaplaceBody z t) ∂ringTime) =
      ENNReal.ofReal (2*Real.sqrt Real.pi*Real.sqrt z) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 z)
  let f := fun t u : ℝ => ENNReal.ofReal (t^(-(1/2):ℝ)*Real.exp (-(u*t)))
  have hm : AEMeasurable (Function.uncurry f) (ringTime.prod ν) := by
    unfold f Function.uncurry
    fun_prop
  have hcut (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal (sqrtLaplaceBody z t) = ∫⁻ u, f t u ∂ν := by
    have hpos := (Real.rpow_pos_of_pos ht (-(1/2:ℝ))).le
    have he (u : ℝ) : f t u =
        ENNReal.ofReal (t^(-(1/2):ℝ))*ENNReal.ofReal (Real.exp (-(u*t))) :=
      ENNReal.ofReal_mul hpos
    simp_rw [he]
    rw [lintegral_const_mul _ (by fun_prop)]
    have hE : Integrable (fun u : ℝ => Real.exp (-(u*t))) ν :=
      (show Continuous (fun u : ℝ => Real.exp (-(u*t))) by fun_prop).intervalIntegrable 0 z |>.1
    rw [← ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ (fun _ => (Real.exp_pos _).le))]
    change _ = ENNReal.ofReal (t^(-(1/2):ℝ))*ENNReal.ofReal (∫ u in Ioc 0 z, Real.exp (-(u*t)))
    rw [exp_on_exposure z t hz.le ht,← ENNReal.ofReal_mul hpos]
    unfold sqrtLaplaceBody
    congr 1
    rw [show (-(3/2):ℝ) = -(1/2)-1 by norm_num, Real.rpow_sub ht,Real.rpow_one]
    ring
  have hInner (u : ℝ) (hu : 0 < u) :
      (∫⁻ t, f t u ∂ringTime) = ENNReal.ofReal (Real.sqrt Real.pi*u^(-(1/2):ℝ)) := by
    have hi := scaledGamma_integrable (1/2) u (by norm_num) hu
    rw [show (1/2:ℝ)-1= -(1/2) by norm_num] at hi
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal hi
        (by filter_upwards [ringTime_ae] with t ht
            exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
    exact congrArg ENNReal.ofReal (gamma_half_integral u hu)
  have hOuter : Integrable (fun u : ℝ => Real.sqrt Real.pi*u^(-(1/2):ℝ)) ν :=
    ((intervalIntegral.intervalIntegrable_rpow' (r:=-(1/2:ℝ)) (by norm_num) (a:=0) (b:=z)).const_mul _).1
  calc
    _ = ∫⁻ t, ∫⁻ u, f t u ∂ν ∂ringTime := lintegral_congr_ae (ringTime_ae.mono hcut)
    _ = ∫⁻ u, ∫⁻ t, f t u ∂ringTime ∂ν := lintegral_lintegral_swap hm
    _ = ∫⁻ u, ENNReal.ofReal (Real.sqrt Real.pi*u^(-(1/2):ℝ)) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) z))] with u hu
      exact hInner u hu.1
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hOuter (by
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) z))] with u hu
        exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hu.1.le _))]
      congr 1
      change ∫ u in Ioc 0 z, Real.sqrt Real.pi*u^(-(1/2):ℝ) = _
      rw [← intervalIntegral.integral_of_le hz.le,intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2))),show (-(1/2:ℝ))+1 = 1/2 by norm_num,
        ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_zero,sub_zero]
      ring

private theorem sqrtLaplace_nonneg (z : ℝ) (hz : 0 < z) :
    0 ≤ᵐ[ringTime] sqrtLaplaceBody z := by
  filter_upwards [ringTime_ae] with t ht
  exact mul_nonneg (Real.rpow_nonneg ht.le _)
    (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [mul_pos hz ht])))

theorem sqrtLaplace_integrable (z : ℝ) (hz : 0 < z) :
    Integrable (sqrtLaplaceBody z) ringTime := by
  refine ⟨?_, (hasFiniteIntegral_iff_ofReal (sqrtLaplace_nonneg z hz)).2 ?_⟩
  · unfold sqrtLaplaceBody
    fun_prop
  · rw [sqrtLaplace_lintegral z hz]
    exact ENNReal.ofReal_lt_top

theorem sqrtLaplace_integral (z : ℝ) (hz : 0 < z) :
    (∫ t, sqrtLaplaceBody z t ∂ringTime) = 2*Real.sqrt Real.pi*Real.sqrt z := by
  rw [integral_eq_lintegral_of_nonneg_ae (sqrtLaplace_nonneg z hz)
    (sqrtLaplace_integrable z hz).aestronglyMeasurable,
    sqrtLaplace_lintegral z hz,ENNReal.toReal_ofReal (by positivity)]

#print axioms sqrtLaplace_integral
end SAQG.Full.Dynamics
