import Quantum.InertiaIntegrals
import Dynamics.PairSpectrum
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Signed unequal-mass rotating-guide coefficient from the actual
two-dimensional continuum pair in Dynamics.PairSpectrum. -/
open MeasureTheory Set Filter
open scoped Topology Interval
noncomputable section
set_option maxHeartbeats 1200000
namespace SAQG.Quantum.RotatingBubble
open SAQG.Full.Dynamics

def bubbleDen (d e r u : ℝ) : ℝ :=
  massInterpolation d e u+parameterFraction u*r

def bubbleCore (d e r : ℝ) : ℝ := ∫ u in (0:ℝ)..1, (bubbleDen d e r u)⁻¹

def bubbleCoreSlope (d e : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, -parameterFraction u/(massInterpolation d e u)^2

private theorem massInterpolation_floor (d e c u : ℝ) (hd : c ≤ d^2) (he : c ≤ e^2)
    (hu : u ∈ Icc (0:ℝ) 1) : c ≤ massInterpolation d e u := by
  simpa [massInterpolation,pairParameter,mix,add_comm] using pairParameter_floor e d c u he hd hu

private theorem parameter_le (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ parameterFraction u ∧ parameterFraction u ≤ 1 := by
  unfold parameterFraction
  constructor
  · exact mul_nonneg hu.1 (by linarith [hu.2])
  · exact (mul_le_mul_of_nonneg_left (show 1-u ≤ 1 by linarith [hu.1]) hu.1).trans
      (by simpa using hu.2)

private theorem den_floor (d e c r u : ℝ) (_hc : 0 < c)
    (hd : c ≤ d^2) (he : c ≤ e^2) (hr : r ∈ Metric.ball (0:ℝ) (c/2))
    (hu : u ∈ Icc (0:ℝ) 1) : c/2 ≤ bubbleDen d e r u := by
  have hz := massInterpolation_floor d e c u hd he hu
  have hf := parameter_le u hu
  have ha : |r| ≤ c/2 := by
    simpa [Metric.mem_ball,Real.dist_eq] using (show dist r 0 ≤ c/2 from hr.le)
  have hfr : |parameterFraction u*r| ≤ c/2 := by
    rw [abs_mul,abs_of_nonneg hf.1]
    exact (mul_le_of_le_one_left (abs_nonneg r) hf.2).trans ha
  have hh := neg_abs_le (parameterFraction u*r)
  unfold bubbleDen
  linarith

private theorem core_integrable (d e : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    IntervalIntegrable (fun u : ℝ => (massInterpolation d e u)⁻¹) volume 0 1 := by
  let c := min (d^2) (e^2)
  have hc : 0 < c := lt_min (sq_pos_of_ne_zero hd) (sq_pos_of_ne_zero he)
  have hz : Continuous (massInterpolation d e) := by unfold massInterpolation; fun_prop
  refine (hz.continuousOn.inv₀ ?_).intervalIntegrable
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  exact (hc.trans_le (massInterpolation_floor d e c u (min_le_left _ _) (min_le_right _ _) hu)).ne'

theorem bubbleCore_hasDeriv (d e : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    HasDerivAt (bubbleCore d e) (bubbleCoreSlope d e) 0 ∧
    IntervalIntegrable (fun u : ℝ => -parameterFraction u/(massInterpolation d e u)^2)
      volume 0 1 := by
  let c := min (d^2) (e^2)
  have hc : 0 < c := lt_min (sq_pos_of_ne_zero hd) (sq_pos_of_ne_zero he)
  let F := fun r u : ℝ => (bubbleDen d e r u)⁻¹
  let D := fun r u : ℝ => -parameterFraction u/(bubbleDen d e r u)^2
  have hf : (∀ᶠ r in 𝓝 (0:ℝ),
      AEStronglyMeasurable (F r) (volume.restrict (uIoc 0 1))) :=
    Eventually.of_forall fun r => (show Measurable (F r) by
      unfold F bubbleDen massInterpolation parameterFraction; fun_prop).aestronglyMeasurable
  have h0 : IntervalIntegrable (F 0) volume 0 1 := by
    simpa [F,bubbleDen] using core_integrable d e hd he
  have hDm : AEStronglyMeasurable (D 0) (volume.restrict (uIoc 0 1)) :=
    (show Measurable (D 0) by
      unfold D bubbleDen massInterpolation parameterFraction; fun_prop).aestronglyMeasurable
  have hflo (u : ℝ) (hu : u ∈ uIoc (0:ℝ) 1) (r : ℝ) (hr : r ∈ Metric.ball 0 (c/2)) :
      0 < bubbleDen d e r u ∧ c/2 ≤ bubbleDen d e r u := by
    rw [uIoc_of_le zero_le_one] at hu
    have h := den_floor d e c r u hc (min_le_left _ _) (min_le_right _ _) hr ⟨hu.1.le,hu.2⟩
    exact ⟨(show 0<c/2 by positivity).trans_le h,h⟩
  have hb : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ uIoc (0:ℝ) 1 →
      ∀ r ∈ Metric.ball (0:ℝ) (c/2), ‖D r u‖ ≤ 1/(c/2)^2 := by
    apply Eventually.of_forall
    intro u hu r hr
    have h := hflo u hu r hr
    rw [uIoc_of_le zero_le_one] at hu
    have hh := parameter_le u ⟨hu.1.le,hu.2⟩
    dsimp only [D]
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg hh.1,abs_of_nonneg (sq_nonneg _)]
    exact (div_le_div_of_nonneg_right hh.2 (sq_nonneg _)).trans
      (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) h.2 2))
  have hDiff : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ uIoc (0:ℝ) 1 →
      ∀ r ∈ Metric.ball (0:ℝ) (c/2), HasDerivAt (fun r => F r u) (D r u) r := by
    apply Eventually.of_forall
    intro u hu r hr
    have h : HasDerivAt (fun s => bubbleDen d e s u) (parameterFraction u) r := by
      simpa [bubbleDen] using ((hasDerivAt_id r).const_mul
        (parameterFraction u)).const_add (massInterpolation d e u)
    exact h.inv (hflo u hu r hr).1.ne'
  have hy := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ : ℝ => (1:ℝ)/(c/2)^2) (Metric.ball_mem_nhds _ (by positivity))
    hf h0 hDm hb (intervalIntegrable_const) hDiff
  constructor
  · change HasDerivAt (fun r : ℝ => ∫ u in (0:ℝ)..1, (bubbleDen d e r u)⁻¹) _ 0
    simpa only [F,D,bubbleCoreSlope,bubbleDen,mul_zero,add_zero] using hy.2
  · simpa [D,bubbleDen] using hy.1

/-- The momentum integral is genuinely the two-dimensional unequal-mass
bubble, with the manuscript's Fourier normalization. The propagator before
the shift carries e, so Dynamics.PairSpectrum's parameter agrees with Z. -/
theorem plane_pair_bubble (d e p : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    (∫ k, barePair |e| |d| p k)/(2*Real.pi)^2 = bubbleCore d e (p^2)/(4*Real.pi) := by
  rw [plane_pair_feynman |e| |d| p (abs_pos.mpr he) (abs_pos.mpr hd)]
  have hh : (fun u => (pairParameter |e| |d| u+parameterFraction u*p^2)⁻¹) =
      (fun u => (bubbleDen d e (p^2) u)⁻¹) := by
    funext u
    simp [pairParameter,mix,bubbleDen,massInterpolation,add_comm]
  rw [hh,← bubbleCore]
  field_simp [Real.pi_ne_zero]
  ring

/-- Nonlocal determinant Hessian per ordered signed-mass pair, with the
real scalar prefactor hbar/2 and the spin-traced Majorana prefactor −hbar/4.
The sign flip comes from the second derivative of log det. -/
def scalarPairResponse (hbar d e A r : ℝ) : ℝ :=
  -hbar/(8*Real.pi)*(((d+e)*A)^2*bubbleCore d e r)

def majoranaPairResponse (hbar d e A r : ℝ) : ℝ :=
  hbar/(8*Real.pi)*(A^2*((d+e)^2+r)*bubbleCore d e r)

theorem scalarPair_positiveKernel (hbar d e A : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    HasDerivAt (scalarPairResponse hbar d e A)
      (hbar/(8*Real.pi)*(∫ u in (0:ℝ)..1, scalarInertiaKernel d e A u)) 0 := by
  have hv : hbar/(8*Real.pi)*(∫ u in (0:ℝ)..1, scalarInertiaKernel d e A u) =
      -hbar/(8*Real.pi)*(((d+e)*A)^2*bubbleCoreSlope d e) := by
    simp only [bubbleCoreSlope,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    unfold scalarInertiaKernel parameterFraction
    ring
  rw [hv]
  exact ((bubbleCore_hasDeriv d e hd he).1.const_mul (((d+e)*A)^2)).const_mul
    (-hbar/(8*Real.pi))

private theorem majoranaKernel_integral (d e A : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    (∫ u in (0:ℝ)..1, majoranaInertiaKernel d e A u) =
      A^2*bubbleCore d e 0 + (A^2*(d+e)^2)*bubbleCoreSlope d e := by
  unfold bubbleCore bubbleCoreSlope
  simp only [bubbleDen,mul_zero,add_zero]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((core_integrable d e hd he).const_mul _)
      ((bubbleCore_hasDeriv d e hd he).2.const_mul _)]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have hn : massInterpolation d e u ≠ 0 :=
    ((lt_min (sq_pos_of_ne_zero hd) (sq_pos_of_ne_zero he)).trans_le
      (massInterpolation_floor d e (min (d^2) (e^2)) u (min_le_left _ _) (min_le_right _ _) hu)).ne'
  unfold majoranaInertiaKernel parameterFraction
  rw [← majorana_square_identity d e u]
  field_simp [hn]
  ring

theorem majoranaPair_positiveKernel (hbar d e A : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    HasDerivAt (majoranaPairResponse hbar d e A)
      (hbar/(8*Real.pi)*(∫ u in (0:ℝ)..1, majoranaInertiaKernel d e A u)) 0 := by
  rw [majoranaKernel_integral d e A hd he]
  have h := ((((hasDerivAt_id (0:ℝ)).const_add ((d+e)^2)).const_mul (A^2)).mul
    (bubbleCore_hasDeriv d e hd he).1).const_mul (hbar/(8*Real.pi))
  change HasDerivAt (fun r : ℝ => hbar/(8*Real.pi)*(A^2*((d+e)^2+r)*bubbleCore d e r)) _ 0
  simpa only [id,mul_one,add_zero,Pi.mul_apply] using h

#print axioms bubbleCore_hasDeriv
#print axioms plane_pair_bubble
#print axioms scalarPair_positiveKernel
#print axioms majoranaPair_positiveKernel
end SAQG.Quantum.RotatingBubble
