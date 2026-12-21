import Quantum.Section07FiniteRail
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! §7 rate observable: true derivative of the same rail energy, and
its pointwise and finite spectral mean-square no-fast-rate estimate. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace SAQG.Quantum.Section07
open MatrixClock

theorem original_rail_derivative (I ν D : ℝ) (hI : 0<I) (hν : 0<ν) :
    HasDerivAt (railCost I ν) (railRate I ν D) D := by
  have hpos : 0<(1+D^2/(I^2*ν^2)) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (by positivity))
  have hbase :
      HasDerivAt (fun x : ℝ => 1+x^2/(I^2*ν^2)) (2*D/(I^2*ν^2)) D := by
    have hd : HasDerivAt (fun x : ℝ=>x) 1 D := hasDerivAt_id D
    have hp : HasDerivAt (fun x : ℝ=>x^2) (2*D) D := by
      simpa using! hd.pow 2
    exact (hp.div_const (I^2*ν^2)).const_add 1
  have h := HasDerivAt.const_mul (I*ν^2) ((hbase.sqrt hpos.ne').sub_const 1)
  have he : (I*ν^2)*(2*D/(I^2*ν^2)/(2*Real.sqrt (1+D^2/(I^2*ν^2))))=
      railRate I ν D := by
    unfold railRate
    field_simp [hI.ne',hν.ne',(Real.sqrt_pos.mpr hpos).ne']
  rw [he] at h
  exact h

theorem original_rail_rate_sq_le (I ν D : ℝ) (hI : 0<I) (hν : 0<ν) :
    railRate I ν D ^ 2≤2*railCost I ν D/I := by
  let t := Real.sqrt (1+D^2/(I^2*ν^2))
  have ht0 : 0≤1+D^2/(I^2*ν^2) := by positivity
  have ht : 1≤t := by
    have hh : (1:ℝ)≤1+D^2/(I^2*ν^2) := le_add_of_nonneg_right (by positivity)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hh
  have hp : 0<t := zero_lt_one.trans_le ht
  have htsq : t^2=1+D^2/(I^2*ν^2) := Real.sq_sqrt ht0
  have hD : D^2=I^2*ν^2*(t^2-1) := by
    rw [htsq,add_sub_cancel_left]
    field_simp [hI.ne',hν.ne']
  have hI' : 0<I^2*t^2 := by positivity
  unfold railRate railCost
  change (D/(I*t))^2≤2*(I*ν^2*(t-1))/I
  rw [div_pow,mul_pow,hD]
  apply (div_le_iff₀ hI').2
  have a : 0≤(t-1)*(2*t+1) := mul_nonneg (sub_nonneg.mpr ht) (by positivity)
  have b : 0≤I^2*ν^2*(t-1)*((t-1)*(2*t+1)) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht)) a
  have heq : 2*(I*ν^2*(t-1))/I*(I^2*t^2)-
      I^2*ν^2*(t^2-1)=I^2*ν^2*(t-1)*((t-1)*(2*t+1)) := by
    field_simp [hI.ne']
    ring
  linarith only [heq,b]

theorem original_actual_fibre_rate_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ClockSpec ι) (P : ℝ) (ψ : Guide ι) :
    (∑ i,finiteLeverWeights C ψ i*railRate C.inertia C.rateCap (P-C.K_hermitian.eigenvalues i)^2)≤
      2*measuredExpectation (C.railInGuide P).toEuclideanLin ψ/C.inertia := by
  rw [original_actual_rail_expectation,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_le_sum (fun i _=>by
    have h := mul_le_mul_of_nonneg_left
      (original_rail_rate_sq_le C.inertia C.rateCap (P-C.K_hermitian.eigenvalues i)
        C.inertia_pos C.rateCap_pos) (finite_lever_weights_nonnegative C ψ i)
    simpa only [←mul_div_assoc,mul_left_comm] using h)

#print axioms original_rail_derivative
#print axioms original_rail_rate_sq_le
#print axioms original_actual_fibre_rate_sq_le
end SAQG.Quantum.Section07
