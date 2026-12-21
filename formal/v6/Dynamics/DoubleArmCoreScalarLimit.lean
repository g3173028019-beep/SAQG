import Dynamics.DoubleArmLadderScaling
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual finite Schwinger coefficients converge at every fixed
polarized number. The factor j/(j+1) is required by the original
imbalance convention Z=S₃/(ℏ sqrt(j(j+1))). -/
noncomputable section
open Filter Topology
namespace SAQG.Full.Dynamics.DoubleArm

def finiteLeftHopping (N k : ℕ) : ℝ :=
  if k=0 then 0 else rescaledSchwingerHopping N (k-1)

def limitingLeftHopping (k : ℕ) : ℝ :=
  if k=0 then 0 else limitingPositionHopping (k-1)

theorem actual_rescaled_schwinger_hopping_atTop (k : ℕ) :
    Tendsto (fun N : ℕ=>rescaledSchwingerHopping N k) atTop (𝓝 (limitingPositionHopping k)) := by
  have hn : Tendsto (fun N : ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun N : ℕ=>1-(k:ℝ)/(N:ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub (hn.const_mul (k:ℝ)))
  have hS := (Real.continuous_sqrt.continuousAt (x := (1:ℝ))).tendsto.comp he
  have ht : Tendsto (fun N : ℕ=>limitingPositionHopping k*Real.sqrt (1-(k:ℝ)/(N:ℝ))) atTop
      (𝓝 (limitingPositionHopping k)) := by
    simpa [Function.comp_def] using hS.const_mul (limitingPositionHopping k)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (k+1)] with N hN
  exact (actual_rescaled_schwinger_hopping N k (by omega) (by omega)).symm

theorem actual_finite_left_hopping_atTop (k : ℕ) :
    Tendsto (fun N : ℕ=>finiteLeftHopping N k) atTop (𝓝 (limitingLeftHopping k)) := by
  by_cases h : k=0
  · simp [finiteLeftHopping,limitingLeftHopping,h,tendsto_const_nhds]
  · simpa [finiteLeftHopping,limitingLeftHopping,h] using actual_rescaled_schwinger_hopping_atTop (k-1)

theorem actual_quadratic_radius_factor_atTop :
    Tendsto (fun N : ℕ=>spinJ N/(spinJ N+1)) atTop (𝓝 1) := by
  have hn : Tendsto (fun N : ℕ=>((N+2:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have h : Tendsto (fun N : ℕ=>1-2*((N+2:ℕ):ℝ)⁻¹) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hn.const_mul (2:ℝ))
  refine h.congr' (Filter.Eventually.of_forall fun N=>?_ )
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hp : 0<(N:ℝ)+2 := by linarith
  have hq : 0<(N:ℝ)/2+1 := by linarith
  unfold spinJ
  push_cast
  field_simp [hp.ne',hq.ne']
  <;> ring

/-- Analytic convergence of the literal three physical entries of
the quadratic quiet Hamiltonian. This neither asserts finite-eigenvalue
convergence nor changes which material parameters are held fixed. -/
theorem actual_quiet_quadratic_band_coefficients_atTop (k : ℕ) (B τ : ℝ) :
    Tendsto (fun N : ℕ=>B*(spinJ N/(spinJ N+1))*
      (finiteLeftHopping N k*finiteLeftHopping N (k-1))) atTop
        (𝓝 (B*(limitingLeftHopping k*limitingLeftHopping (k-1)))) ∧
    Tendsto (fun N : ℕ=>B*(spinJ N/(spinJ N+1))*
      ((finiteLeftHopping N k)^2+(rescaledSchwingerHopping N k)^2)+τ*(k:ℝ)) atTop
        (𝓝 (B*((limitingLeftHopping k)^2+(limitingPositionHopping k)^2)+τ*(k:ℝ))) ∧
    Tendsto (fun N : ℕ=>B*(spinJ N/(spinJ N+1))*
      (rescaledSchwingerHopping N k*rescaledSchwingerHopping N (k+1))) atTop
        (𝓝 (B*(limitingPositionHopping k*limitingPositionHopping (k+1)))) := by
  have h := actual_quadratic_radius_factor_atTop.const_mul B
  have L := actual_finite_left_hopping_atTop k
  have R := actual_rescaled_schwinger_hopping_atTop k
  refine ⟨?_, ?_, ?_⟩
  · simpa using h.mul (L.mul (actual_finite_left_hopping_atTop (k-1)))
  · simpa using (h.mul ((L.pow 2).add (R.pow 2))).add_const (τ*(k:ℝ))
  · simpa using h.mul (R.mul (actual_rescaled_schwinger_hopping_atTop (k+1)))

#print axioms actual_rescaled_schwinger_hopping_atTop
#print axioms actual_quadratic_radius_factor_atTop
#print axioms actual_quiet_quadratic_band_coefficients_atTop
end SAQG.Full.Dynamics.DoubleArm
