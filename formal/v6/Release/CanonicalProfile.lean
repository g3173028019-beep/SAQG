import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Part V, “The release profile is an additional physical law”.
An exact finite-interval form of the canonical change. The endpoints encode
the actual tails: R(0) = ψ, q(0)=1, R(b)=0 for compact incident support.
The Hilbert integrand permits arbitrary coherent complex amplitudes.
-/
namespace SAQG.Release.Canonical
open scoped InnerProductSpace Interval
open MeasureTheory Set

noncomputable def density (χ : ℝ) (q : ℝ → ℝ) (R : ℝ → ℂ) (x : ℝ) : ℝ :=
  χ*Complex.normSq (R x)/q x

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

noncomputable def releaseValue (χ : ℝ) (q : ℝ → ℝ) (R : ℝ → ℂ)
    (v g : ℝ → G) (x : ℝ) : G :=
  g x - ((χ : ℂ) * R x / (q x : ℂ)) • v x

/-- The Hilbert norm difference gives the flux term exactly, including the
coherent real inner product of the original profile with the tail. -/
theorem release_value_norm (χ q : ℝ) (R : ℂ) (v g : G) :
    ‖g - ((χ : ℂ)*R/(q : ℂ)) • v‖^2 - ‖g‖^2 =
    - 2*χ/q * (star R * inner ℂ v g).re + χ^2/q^2 * Complex.normSq R * ‖v‖^2 := by
  have hc : (χ : ℂ)*R/(q : ℂ) = ((χ/q : ℝ) : ℂ)*R := by
    rw [Complex.ofReal_div]
    exact mul_div_right_comm _ _ _
  rw [hc, norm_sub_sq (𝕜 := ℂ), inner_re_symm (𝕜 := ℂ) g _,
    inner_smul_left, norm_smul, mul_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_mul, Complex.normSq_ofReal]
  have hcast : star (((χ/q : ℝ) : ℂ)*R) = ((χ/q : ℝ) : ℂ)*star R := by
    rw [star_mul']
    congr 1
  change ‖g‖^2 - 2 * (star (((χ/q : ℝ) : ℂ)*R) * inner ℂ v g).re +
    ((χ/q)*(χ/q) * Complex.normSq R) * ‖v‖^2 - ‖g‖^2 = _
  rw [hcast, mul_assoc]
  change ‖g‖^2 - 2 * RCLike.re (((χ/q : ℝ) : ℂ)*(star R * inner ℂ v g)) +
    ((χ/q)*(χ/q) * Complex.normSq R) * ‖v‖^2 - ‖g‖^2 = _
  simp [Complex.mul_re]
  ring

/-- The endpoint term comes from the derivative of χ|R|²/q. Write real and
imaginary derivatives explicitly to avoid assuming a complex holomorphic
derivative for the real-variable wave packet. -/
theorem derivative_energy (χ : ℝ) (q : ℝ → ℝ) (R : ℝ → ℂ) (v g : ℝ → G)
    (x : ℝ) (hqx : q x ≠ 0)
    (hq : HasDerivAt q (-χ * ‖v x‖^2) x)
    (hre : HasDerivAt (fun u => (R u).re) (-(inner ℂ (v x) (g x)).re) x)
    (him : HasDerivAt (fun u => (R u).im) (-(inner ℂ (v x) (g x)).im) x) :
    HasDerivAt (density χ q R)
      (‖releaseValue χ q R v g x‖^2-‖g x‖^2) x := by
  unfold density releaseValue
  rw [release_value_norm]
  have hsq := ((hre.mul hre).add (him.mul him)).const_mul χ
  convert hsq.div hq hqx using 1
  · ext u
    simp [Complex.normSq_apply]
  · simp [Complex.normSq_apply, Complex.mul_re]
    field_simp [hqx]
    ring

/-- Exact canonical norm subtraction, after collecting all of a fixed finite
relative-mass band. No claim is made that this identifies outgoing detector
positions instantly or proves a causal release history. -/
theorem integrated_release_norm (χ : ℝ) (q : ℝ → ℝ) (R : ℝ → ℂ)
    (v g : ℝ → G) (a b : ℝ)
    (hqx : ∀ x ∈ uIcc a b, q x ≠ 0)
    (hq : ∀ x ∈ uIcc a b, HasDerivAt q (-χ * ‖v x‖^2) x)
    (hre : ∀ x ∈ uIcc a b,
      HasDerivAt (fun u => (R u).re) (-(inner ℂ (v x) (g x)).re) x)
    (him : ∀ x ∈ uIcc a b,
      HasDerivAt (fun u => (R u).im) (-(inner ℂ (v x) (g x)).im) x)
    (input : IntervalIntegrable (fun x => ‖g x‖^2) volume a b)
    (output : IntervalIntegrable (fun x => ‖releaseValue χ q R v g x‖^2) volume a b)
    (first : q a = 1) (last : R b = 0) :
    (∫ x in a..b, ‖releaseValue χ q R v g x‖^2) =
    (∫ x in a..b, ‖g x‖^2) - χ * Complex.normSq (R a) := by
  have hderiv := fun x hx => derivative_energy χ q R v g x (hqx x hx)
    (hq x hx) (hre x hx) (him x hx)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (output.sub input)
  rw [intervalIntegral.integral_sub output input] at hh
  simp [density, first, last] at hh
  linarith

#print axioms release_value_norm
#print axioms derivative_energy
#print axioms integrated_release_norm
end SAQG.Release.Canonical
