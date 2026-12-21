import Release.CanonicalProfile
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Genuine half-line limit for the canonical triangular change, using
the exact endpoint at zero and vanishing true incident overlap tails.
Derivatives here are those of the specified q and R with the displayed
regularity. No claim about time-dependent emission is made. -/
namespace SAQG.Release.Canonical
open Filter MeasureTheory Set
open scoped Topology Interval InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem halfline_canonical_norm (χ κ : ℝ) (q : ℝ → ℝ) (v g : ℝ → G)
    (hf : IntegrableOn (fun s => inner ℂ (v s) (g s)) (Ioi 0))
    (hκ : 0 < κ) (hqpos : ∀ s ≥ 0, κ ≤ q s) (hq0 : q 0 = 1)
    (hq : ∀ s ≥ 0, HasDerivAt q (-χ * ‖v s‖^2) s)
    (input : IntegrableOn (fun s => ‖g s‖^2) (Ioi 0)) :
    let R := fun s => ∫ u in Ioi s, inner ℂ (v u) (g u)
    (∀ s ≥ 0, HasDerivAt (fun u => (R u).re) (-(inner ℂ (v s) (g s)).re) s) →
    (∀ s ≥ 0, HasDerivAt (fun u => (R u).im) (-(inner ℂ (v s) (g s)).im) s) →
    IntegrableOn (fun s => ‖releaseValue χ q R v g s‖^2) (Ioi 0) →
    (∫ s in Ioi 0, ‖releaseValue χ q R v g s‖^2) =
      (∫ s in Ioi 0, ‖g s‖^2) - χ*Complex.normSq (R 0) := by
  intro R hre him output
  let a := fun s => ‖releaseValue χ q R v g s‖^2
  let b := fun s => ‖g s‖^2
  have he : ∀ᶠ t : ℝ in atTop,
      (∫ s in 0..t, a s) - (∫ s in 0..t, b s) =
        density χ q R t - χ * Complex.normSq (R 0) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hi : IntervalIntegrable a volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      exact output.mono_set (fun s hs => hs.1)
    have hj : IntervalIntegrable b volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      exact input.mono_set (fun s hs => hs.1)
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (density χ q R) (a s-b s) s := by
      rw [uIcc_of_le ht]
      exact fun s hs => derivative_energy χ q R v g s
        (hκ.trans_le (hqpos s hs.1)).ne' (hq s hs.1) (hre s hs.1) (him s hs.1)
    rw [←intervalIntegral.integral_sub hi hj, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.sub hj)]
    simp only [density,hq0,div_one]
  have hR : Tendsto R atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  have hs : Tendsto (fun t => |χ| *Complex.normSq (R t)/κ) atTop (𝓝 0) := by
    have H := (Complex.continuous_normSq.continuousAt.tendsto.comp hR).const_mul |χ|
    simpa using H.div_const κ
  have hD : Tendsto (density χ q R) atTop (𝓝 0) := by
    have hsn : Tendsto (fun t => -(|χ| * Complex.normSq (R t)/κ)) atTop (𝓝 0) := by
      simpa only [neg_zero] using hs.neg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hsn hs
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have hbound : |density χ q R t| ≤ |χ| *Complex.normSq (R t)/κ := by
        rw [density,abs_div,abs_mul,abs_of_nonneg (Complex.normSq_nonneg _),
          abs_of_pos (hκ.trans_le (hqpos t ht))]
        exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (Complex.normSq_nonneg _))
          hκ (hqpos t ht)
      simpa using (abs_le.mp hbound).1
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have hbound : |density χ q R t| ≤ |χ| *Complex.normSq (R t)/κ := by
        rw [density,abs_div,abs_mul,abs_of_nonneg (Complex.normSq_nonneg _),
          abs_of_pos (hκ.trans_le (hqpos t ht))]
        exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (Complex.normSq_nonneg _))
          hκ (hqpos t ht)
      exact (abs_le.mp hbound).2
  have h₁ := (intervalIntegral_tendsto_integral_Ioi 0 output tendsto_id).sub
    (intervalIntegral_tendsto_integral_Ioi 0 input tendsto_id)
  have h₂ : Tendsto (fun t : ℝ => (∫ s in 0..t, a s) - (∫ s in 0..t, b s)) atTop
      (𝓝 (0-χ*Complex.normSq (R 0))) :=
    (hD.sub (tendsto_const_nhds (x := χ*Complex.normSq (R 0)))).congr'
      (Filter.Eventually.mono he (fun _ e => e.symm))
  have ht := tendsto_nhds_unique h₁ h₂
  linarith

#print axioms halfline_canonical_norm
end
end SAQG.Release.Canonical
