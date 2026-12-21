import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.ProjIcc

/-! Parameter-continuous Volterra primitives and the exact positive-time
weighted integral estimate. Parameter growth need not be uniformly
bounded: the estimate uses a positive rate chosen at each parameter. -/
namespace SAQG.Release.WeightedVolterra
open Set MeasureTheory
open scoped Interval Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem continuous_primitive {P E : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : P × ℝ → E) (hf : Continuous f) :
    Continuous (fun z : P × ℝ => ∫ s in 0..z.2, f (z.1,s)) := by
  have h : Continuous (fun xy : (P×ℝ)×ℝ => f (xy.1.1,xy.1.2*xy.2)) := by fun_prop
  have hi : Continuous (fun z : P × ℝ => ∫ s in Icc (0:ℝ) 1, f (z.1,z.2*s)) :=
    continuous_parametric_integral_of_continuous (f:=fun (z : P×ℝ) (s : ℝ) => f (z.1,z.2*s)) h isCompact_Icc
  have he (z : P × ℝ) :
      ∫ s in 0..z.2, f (z.1,s) =
        z.2 • (∫ s in Icc (0:ℝ) 1, f (z.1,z.2*s)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [mul_zero,mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
        (fun s : ℝ => f (z.1,s)) z.2).symm
  simp_rw [he]
  exact continuous_snd.smul hi

theorem exponential_primitive (M t : ℝ) (hM : 0<M) :
    (∫ s in 0..t, Real.exp (2*M*s)) = (Real.exp (2*M*t)-1)/(2*M) := by
  have hne : 2*M≠0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.exp hne, mul_zero,integral_exp,
    Real.exp_zero,smul_eq_mul]
  exact (div_eq_inv_mul _ _).symm

theorem weighted_integral_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M C t : ℝ) (hM : 0<M) (hC : 0≤C) (ht : 0≤t)
    (f : ℝ→E) (hf : ∀ s∈Ioc 0 t, ‖f s‖≤M*C*Real.exp (2*M*s)) :
    ‖Real.exp (-(2*M*t)) • (∫ s in 0..t, f s)‖≤C/2 := by
  have hc : Continuous (fun s : ℝ => M*C*Real.exp (2*M*s)) := by fun_prop
  have H : ‖∫ s in 0..t, f s‖ ≤ M*C*((Real.exp (2*M*t)-1)/(2*M)) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (f:=f) ht
      (ae_of_all volume hf) (hc.intervalIntegrable 0 t)
    simpa only [intervalIntegral.integral_const_mul,exponential_primitive M t hM] using h
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  have he : Real.exp (-(2*M*t))*Real.exp (2*M*t)=1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ ≤ Real.exp (-(2*M*t))*(M*C*((Real.exp (2*M*t)-1)/(2*M))) :=
      mul_le_mul_of_nonneg_left H (Real.exp_pos _).le
    _ = (C/2)*(1-Real.exp (-(2*M*t))) := by
      have hne : M≠0 := hM.ne'
      have ha : M*C*((Real.exp (2*M*t)-1)/(2*M)) =
          C/2*(Real.exp (2*M*t)-1) := by
        field_simp
      rw [ha]
      calc
        _ = (C/2)*(Real.exp (-(2*M*t))*Real.exp (2*M*t)-Real.exp (-(2*M*t))) := by ring
        _ = _ := by rw [he]
    _ ≤ C/2 := mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-(2*M*t))])

#print axioms continuous_primitive
#print axioms weighted_integral_half
end
end SAQG.Release.WeightedVolterra
