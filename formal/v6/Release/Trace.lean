import Release.Vacuum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Lines 9264–9279. If the determinant ratio constructed from the canonical
sector has positive cubic-log coefficient, the 4d Euclidean radial trace
does not exist as an integrable correction; this does not assert the actual
microscopic theory has that determinant. -/
namespace SAQG.Release.Trace
open Filter Set MeasureTheory
open scoped Topology

/-- Transition from the two channel combinations U=z(B₀-zV) and T=-χz+δ
to the normalized determinant. No asymptotic equivalence is used here. -/
theorem determinant_ratio_exact (V B₀ χ δ z κ : ℝ)
    (hκ : κ = 1-χ*B₀) (hκ0 : 0 < κ) (hz : 0 < z) :
    (1+(-χ*z+δ)*V)/κ-1 =
      (χ*(z*(B₀-z*V))+δ*(z*V))/(κ*z) := by
  field_simp [hκ0.ne', hz.ne']
  rw [hκ]
  ring

private theorem log_slope :
    Tendsto (fun t : ℝ => Real.log (1+t)/t) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
  have h := (Real.hasDerivAt_log (x:=1) (by norm_num)).tendsto_slope_zero
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using h

theorem determinant_log_asymptotic (D : ℝ → ℝ) (m c : ℝ)
    (hm : 0 < m) (hc : 0 < c)
    (h : Tendsto (fun L : ℝ => m*Real.exp L*(D L-1)/L^3) atTop (𝓝 c)) :
    Tendsto (fun L : ℝ => m*Real.exp L*Real.log (D L)/L^3) atTop (𝓝 c) := by
  have hgrowth : Tendsto (fun L : ℝ => m*Real.exp L/L^3) atTop atTop := by
    simpa [mul_div_assoc] using (Real.tendsto_exp_div_pow_atTop 3).const_mul_atTop hm
  have h0 : Tendsto (fun L => D L-1) atTop (𝓝 0) := by
    apply (h.div_atTop hgrowth).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    have hz : 0 < m*Real.exp L := by positivity
    field_simp [hz.ne', hL.ne']
  have hne : ∀ᶠ L in atTop, D L-1 ≠ 0 := by
    filter_upwards [h.eventually (lt_mem_nhds hc)] with L hpos
    intro he
    rw [he, mul_zero, zero_div] at hpos
    exact (lt_irrefl 0) hpos
  have hp : Tendsto (fun L => D L-1) atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, hne⟩
  have hh := (log_slope.comp hp).mul h
  have hc' : 1*c = c := one_mul c
  rw [hc'] at hh
  apply hh.congr'
  filter_upwards [hne] with L hL
  simp only [Function.comp_def, show 1+(D L-1) = D L by ring]
  field_simp [hL]

/-- Connecting the actual shifted log-energy cut to the four-dimensional
radial trace: for z=m exp L, the weighted determinant integrand tends to
+∞. This uses the massive-cut result and no input about a UV regulator. -/
theorem trace_integrand_unbounded (D : ℝ → ℝ) (m c : ℝ)
    (hm : 0 < m) (hc : 0 < c)
    (h : Tendsto (fun L : ℝ => m*Real.exp L *
      (D (m*Real.exp L)-1)/L^3) atTop (𝓝 c)) :
    Tendsto (fun z : ℝ => z*Real.log (D z)) atTop atTop := by
  have hh := determinant_log_asymptotic (fun L => D (m*Real.exp L)) m c hm hc h
  have hl : Tendsto (fun z : ℝ => Real.log (z/m)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hm)
  have h' : Tendsto (fun L : ℝ => m*Real.exp L*Real.log (D (m*Real.exp L))) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ((tendsto_pow_atTop (show 3 ≠ 0 by decide)).const_mul_atTop
      (show 0 < c/2 by positivity))
    filter_upwards [hh.eventually (lt_mem_nhds (show c/2<c by linarith)),
      eventually_gt_atTop (0:ℝ)] with L hL hL0
    change c/2 < m * Real.exp L * Real.log (D (m * Real.exp L)) / L^3 at hL
    exact ((lt_div_iff₀ (pow_pos hL0 _)).mp hL).le
  apply (h'.comp hl).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  simp [Real.exp_log (div_pos hz hm), mul_div_cancel₀ z hm.ne']

/-- No absolute radial trace over any tail. Indeed once z log D≥1, an
integrable weighted trace would dominate the nonintegrable constant on an
infinite Lebesgue-measure interval. -/
theorem trace_not_integrable (D : ℝ → ℝ) (m c q : ℝ)
    (hm : 0 < m) (hc : 0 < c)
    (h : Tendsto (fun L : ℝ => m*Real.exp L *
      (D (m*Real.exp L)-1)/L^3) atTop (𝓝 c)) :
    ¬ IntegrableOn (fun z : ℝ => z*Real.log (D z)) (Ioi q) := by
  intro hInt
  obtain ⟨b, hb⟩ := eventually_atTop.1 ((trace_integrand_unbounded D m c hm hc h).eventually_ge_atTop 1)
  let a := max q b
  have hasub : Ioi a ⊆ Ioi q := Ioi_subset_Ioi (le_max_left _ _)
  have hgt : ∀ z ∈ Ioi a, 1 ≤ z*Real.log (D z) := by
    intro z hz
    exact hb z ((le_max_right _ _).trans (show a ≤ z from hz.le))
  have hv : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioi a) := by
    let hI : Integrable _ (volume.restrict (Ioi a)) := hInt.mono_set hasub
    refine hI.mono aestronglyMeasurable_const ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
      fun z hz => by simpa using (hgt z hz).trans (le_abs_self _))
  simp [integrableOn_const_iff, Real.volume_Ioi] at hv

/-- Glue the spectral tail to the determinant and retain controlled errors
from the compact low-energy part and δ zV. Their boundedness can be checked
against a specific positive spectral measure without changing the coefficient.
-/
theorem determinant_from_spectral_tail (D tail rem : ℝ → ℝ) (χ κ m a M : ℝ)
    (hκ : 0 < κ) (hm : 0 < m)
    (cut : Tendsto (fun L : ℝ => tail L/L^3) atTop (𝓝 a))
    (bounded : ∀ᶠ L in atTop, |rem L| ≤ M)
    (identity : ∀ᶠ L in atTop,
      D L-1=(χ*tail L+rem L)/(κ*(m*Real.exp L))) :
    Tendsto (fun L : ℝ => m*Real.exp L*(D L-1)/L^3) atTop (𝓝 (χ*a/κ)) := by
  have hM : Tendsto (fun L : ℝ => M/L^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (show 3 ≠ 0 by decide))
  have hlower : Tendsto (fun L : ℝ => -M/L^3) atTop (𝓝 0) := by
    simpa only [neg_div, neg_zero] using hM.neg
  have hr : Tendsto (fun L : ℝ => rem L/L^3) atTop (𝓝 0) := by
    refine hlower.squeeze' hM ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ), bounded] with L hL hb
      exact (div_le_div_iff_of_pos_right (pow_pos hL _)).mpr (abs_le.mp hb).1
    · filter_upwards [eventually_gt_atTop (0:ℝ), bounded] with L hL hb
      exact (div_le_div_iff_of_pos_right (pow_pos hL _)).mpr (abs_le.mp hb).2
  have hh := ((cut.const_mul χ).add hr).div_const κ
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [identity] with L hL
  rw [hL]
  have hz : m*Real.exp L ≠ 0 := by positivity
  field_simp [hκ.ne', hz]

/-- Fulfillment of the two UV statements for the explicitly prescribed
canonical continuum determinant. The bounded remainder packages only the
compact low-energy part of z(B₀−zV) and the bounded correction δ zV; it does not
include a formally unquantified ultraviolet contour. -/
theorem actual_canonical_vacuum_divergence
    (D rem cfun K : ℝ → ℝ) (m F χ κ C₀ cInf M_rescaled M_error q : ℝ)
    (hm : 0 < m) (hF : 0 < F) (hχ : 0 < χ) (hκ : 0 < κ)
    (hcInf : 0 < cInf) (hC₀ : C₀ ≠ 0)
    (hcM : Measurable cfun) (hKM : Measurable K)
    (hK : Tendsto (fun t : ℝ => K (m*Real.exp t)/t) atTop (𝓝 C₀))
    (hc : Tendsto cfun atTop (𝓝 cInf))
    (hbound : ∀ t>0, |Vacuum.profileCoefficient cfun K m F t| ≤ M_rescaled)
    (hrem : ∀ᶠ L in atTop, |rem L| ≤ M_error)
    (hDet : ∀ᶠ L in atTop, D (m*Real.exp L)-1 =
      (χ*(∫ s in Ioi m, (s*(m*Real.exp L)/(s+m*Real.exp L)) *
        (cfun s * (K s/(F*s))^2)) + rem L)/(κ*(m*Real.exp L))) :
    ¬ IntegrableOn (fun z : ℝ => z*Real.log (D z)) (Ioi q) := by
  let c := χ*(cInf*C₀^2/(3*F^2))/κ
  have hc0 : 0 < c := by
    unfold c
    exact div_pos (mul_pos hχ (div_pos (mul_pos hcInf (sq_pos_of_ne_zero hC₀)) (by positivity))) hκ
  apply trace_not_integrable D m c q hm hc0
  exact determinant_from_spectral_tail (fun L => D (m*Real.exp L)) _ rem χ κ m _ _ hκ hm
    (Vacuum.actual_supported_tail cfun K m F C₀ cInf M_rescaled hm hF hcM hKM hK hc hbound) hrem hDet

#print axioms actual_canonical_vacuum_divergence
#print axioms determinant_from_spectral_tail
#print axioms determinant_ratio_exact
#print axioms determinant_log_asymptotic
#print axioms trace_integrand_unbounded
#print axioms trace_not_integrable
end SAQG.Release.Trace
