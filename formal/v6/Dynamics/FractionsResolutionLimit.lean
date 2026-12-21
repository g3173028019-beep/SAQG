import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The exact §19 static error estimate implies convergence along any
three independently diverging positive resolutions. It does not
assert pointwise convergence of singular spectral thresholds. -/
namespace SAQG.Full.Dynamics.Fractions
open Filter
open scoped Topology

theorem section19_resolution_errors_tend_zero {ι : Type} {l : Filter ι}
    (dA dB R : ι→ℕ) (a b p₀ ζ₀ w : ℝ) (E : ι→ℝ)
    (hA : Tendsto dA l atTop) (hB : Tendsto dB l atTop) (hR : Tendsto R l atTop)
    (hζ₀ : 0≤ζ₀) (hζ₁ : ζ₀<1)
    (bounds : ∀ᶠ i in l,0≤E i ∧
       E i≤(a^2/(dA i:ℝ)^2+b^2/(dB i:ℝ)^2)/(12*w^3)+(1-p₀)*ζ₀^(2*R i-1)/w) :
    Tendsto E l (𝓝 0) := by
  let U := fun i => (a^2/(dA i:ℝ)^2+b^2/(dB i:ℝ)^2)/(12*w^3)+(1-p₀)*ζ₀^(2*R i-1)/w
  have hA' : Tendsto (fun i => ((dA i:ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hA)
  have hB' : Tendsto (fun i => ((dB i:ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hB)
  have hA'' : Tendsto (fun i => a^2/(dA i:ℝ)^2) l (𝓝 0) := by
    simpa only [inv_pow,div_eq_mul_inv,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] using
      (hA'.pow 2).const_mul (a^2)
  have hB'' : Tendsto (fun i => b^2/(dB i:ℝ)^2) l (𝓝 0) := by
    simpa only [inv_pow,div_eq_mul_inv,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] using
      (hB'.pow 2).const_mul (b^2)
  have hR' : Tendsto (fun i => 2*R i-1) l atTop := by
    apply tendsto_atTop_mono' _ _ hR
    have H : ∀ᶠ i in l,1≤R i := hR.eventually (eventually_ge_atTop 1)
    exact H.mono (fun i hi => by change R i≤2*R i-1; omega)
  have hζ := (tendsto_pow_atTop_nhds_zero_of_lt_one hζ₀ hζ₁).comp hR'
  have hU : Tendsto U l (𝓝 0) := by
    have H₁ := (hA''.add hB'').div_const (12*w^3)
    have H₂ := (hζ.const_mul (1-p₀)).div_const w
    simpa only [U,Function.comp_def,zero_add,mul_zero,zero_div] using H₁.add H₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (bounds.mono (fun i hi => hi.1)) (bounds.mono (fun i hi => hi.2))

#print axioms section19_resolution_errors_tend_zero
end SAQG.Full.Dynamics.Fractions
