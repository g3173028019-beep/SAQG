import Release.CanonicalProfile
import Mathlib.Analysis.Analytic.Uniqueness

/-! The ordered canonical profile from lines 9284–9325. This checks the
normalization and the reconstruction of both quadratures of the common
microscopic overlap on a finite band, not recovery of an arbitrary quantum
field by a causal detector. A separate identity-theorem consequence checks
why an actual one-sided opening cannot be analytic through its threshold. -/
namespace SAQG.Release.Reconstruction
open SAQG.Release.Canonical
open MeasureTheory Set Filter
open scoped InnerProductSpace Interval Topology

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem releaseOverlap_eq (χ : ℝ) (q : ℝ → ℝ) (R : ℝ → ℂ)
    (v g : ℝ → G) (x : ℝ) :
    inner ℂ (v x) (releaseValue χ q R v g x) =
      inner ℂ (v x) (g x) - ((χ : ℂ)*R x/(q x : ℂ)) * ((‖v x‖^2:ℝ):ℂ) := by
  simp [releaseValue, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]

theorem tail_quotient_real (χ : ℝ) (q : ℝ → ℝ) (R : ℝ → ℂ) (v g : ℝ → G)
    (x : ℝ) (hn : q x ≠ 0)
    (hq : HasDerivAt q (-χ*‖v x‖^2) x)
    (hR : HasDerivAt (fun s => (R s).re) (-(inner ℂ (v x) (g x)).re) x) :
    HasDerivAt (fun s => (R s).re/q s)
      (-(inner ℂ (v x) (releaseValue χ q R v g x)).re/q x) x := by
  have H := hR.div hq hn
  convert H using 1
  rw [releaseOverlap_eq]
  simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.normSq_apply]
  field_simp [hn]
  simp [← Complex.ofReal_pow]
  ring

theorem tail_quotient_imag (χ : ℝ) (q : ℝ → ℝ) (R : ℝ → ℂ) (v g : ℝ → G)
    (x : ℝ) (hn : q x ≠ 0)
    (hq : HasDerivAt q (-χ*‖v x‖^2) x)
    (hR : HasDerivAt (fun s => (R s).im) (-(inner ℂ (v x) (g x)).im) x) :
    HasDerivAt (fun s => (R s).im/q s)
      (-(inner ℂ (v x) (releaseValue χ q R v g x)).im/q x) x := by
  have H := hR.div hq hn
  convert H using 1
  rw [releaseOverlap_eq]
  simp [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_im, Complex.normSq_apply]
  field_simp [hn]
  simp [← Complex.ofReal_pow]
  ring

/-- With the prescribed terminal cutoff and q(a)=1, both quadratures of ψ=R(a)
are reconstructed by integrating the normalized post-transformation overlap.
The formulas do not require the overlap to have known phase or either
incoming channel to be monochromatic. -/
theorem reconstruct_both_quadratures (χ : ℝ) (q : ℝ → ℝ) (R : ℝ → ℂ)
    (v g : ℝ → G) (a b : ℝ)
    (hqx : ∀ x ∈ uIcc a b, q x ≠ 0)
    (hq : ∀ x ∈ uIcc a b, HasDerivAt q (-χ * ‖v x‖^2) x)
    (hre : ∀ x ∈ uIcc a b,
      HasDerivAt (fun u => (R u).re) (-(inner ℂ (v x) (g x)).re) x)
    (him : ∀ x ∈ uIcc a b,
      HasDerivAt (fun u => (R u).im) (-(inner ℂ (v x) (g x)).im) x)
    (reInt : IntervalIntegrable
      (fun x => (inner ℂ (v x) (releaseValue χ q R v g x)).re / q x) volume a b)
    (imInt : IntervalIntegrable
      (fun x => (inner ℂ (v x) (releaseValue χ q R v g x)).im / q x) volume a b)
    (first : q a = 1) (last : R b = 0) :
    (∫ x in a..b, (inner ℂ (v x) (releaseValue χ q R v g x)).re / q x) = (R a).re ∧
      (∫ x in a..b, (inner ℂ (v x) (releaseValue χ q R v g x)).im / q x) = (R a).im := by
  let reF := fun x => (inner ℂ (v x) (releaseValue χ q R v g x)).re / q x
  let imF := fun x => (inner ℂ (v x) (releaseValue χ q R v g x)).im / q x
  have reE : (fun x => -(inner ℂ (v x) (releaseValue χ q R v g x)).re / q x) = -reF := by
    funext x
    exact neg_div _ _
  have imE : (fun x => -(inner ℂ (v x) (releaseValue χ q R v g x)).im / q x) = -imF := by
    funext x
    exact neg_div _ _
  have hhre : (∫ x in a..b, (-reF) x) = (R b).re/q b - (R a).re/q a := by
    rw [← reE]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => tail_quotient_real χ q R v g x (hqx x hx) (hq x hx) (hre x hx))
    rw [reE]
    exact reInt.neg
  have hhim : (∫ x in a..b, (-imF) x) = (R b).im/q b - (R a).im/q a := by
    rw [← imE]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => tail_quotient_imag χ q R v g x (hqx x hx) (hq x hx) (him x hx))
    rw [imE]
    exact imInt.neg
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, last, first] at hhre hhim
  simp only [Complex.zero_re, Complex.zero_im, zero_div, div_one, zero_sub, neg_inj] at hhre hhim
  exact ⟨hhre, hhim⟩

/-- Two profiles with the same hypothesized analytic continuation cannot
agree on a left neighborhood but separate above the threshold within the
same connected analytic domain. To apply this to physical compact support,
one must still prove the Paley–Wiener bridge for the exact outgoing
distribution; this theorem does not assume support propagation. -/
theorem one_sided_opening_not_analytic (full below : ℝ → ℝ) (U : Set ℝ)
    (hU : IsPreconnected U) (x y : ℝ) (hx : x∈U) (hy : y∈U)
    (hbase : AnalyticOnNhd ℝ below U) (left : full =ᶠ[𝓝 x] below)
    (opening : full y ≠ below y) : ¬ AnalyticOnNhd ℝ full U := by
  intro hfull
  exact opening (hfull.eqOn_of_preconnected_of_eventuallyEq hbase hU hx left hy)

#print axioms releaseOverlap_eq
#print axioms tail_quotient_real
#print axioms tail_quotient_imag
#print axioms reconstruct_both_quadratures
#print axioms one_sided_opening_not_analytic
end SAQG.Release.Reconstruction
