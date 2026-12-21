import Release.ScalarRetardedWeakGreen
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! A genuine curved specialization of the scalar wave operator in §35.
On a spatially flat four-dimensional FLRW chart in conformal time,
the metric is `a² diag(-1,1,1,1)`, and the volume coefficient is `a⁴`.
The following is the exact conjugation of the fixed-spatial-Fourier
mode of `-Box_g + m²`, not a claim of arbitrary Lorentzian PDE existence. -/
namespace SAQG.Release.ConformalScalarKG
open MeasureTheory Set
open scoped Topology
noncomputable section

def mode (a a₁ p massSq f f₁ f₂ : ℝ) : ℝ :=
  (f₂ + 2*(a₁/a)*f₁ + p^2*f)/a^2 + massSq*f

theorem divergence_mode (a a₁ f f₁ : ℝ→ℝ) (f₂ : ℝ→ℝ) (p massSq t : ℝ)
    (ha : a t ≠ 0) (ha₁ : HasDerivAt a (a₁ t) t) (hf₂ : HasDerivAt f₁ (f₂ t) t) :
    deriv (fun u => a u^2*f₁ u) t / a t^4 + p^2*f t/a t^2 + massSq*f t =
      mode (a t) (a₁ t) p massSq (f t) (f₁ t) (f₂ t) := by
  have H := ((ha₁.pow 2).mul hf₂).deriv
  change deriv (fun u => a u^2*f₁ u) t = _ at H
  rw [H]
  simp only [Pi.pow_apply]
  unfold mode
  field_simp
  ring

theorem conformal_mode_values (a a₁ a₂ p massSq f f₁ f₂ : ℝ) (ha : a≠0) :
    a^3 * mode a a₁ p massSq f f₁ f₂ =
      (a₂*f + 2*a₁*f₁ + a*f₂) + (p^2+massSq*a^2-a₂/a)*(a*f) := by
  unfold mode
  field_simp
  ring

theorem rescaled_first (a a₁ f f₁ : ℝ→ℝ) {t : ℝ}
    (ha : HasDerivAt a (a₁ t) t) (hf : HasDerivAt f (f₁ t) t) :
    HasDerivAt (fun u => a u*f u) (a₁ t*f t+a t*f₁ t) t := by
  exact ha.mul hf

theorem rescaled_second (a a₁ a₂ f f₁ f₂ : ℝ→ℝ) {t : ℝ}
    (ha : HasDerivAt a (a₁ t) t) (ha₁ : HasDerivAt a₁ (a₂ t) t)
    (hf : HasDerivAt f (f₁ t) t) (hf₁ : HasDerivAt f₁ (f₂ t) t) :
    HasDerivAt (fun u => a₁ u*f u+a u*f₁ u)
      (a₂ t*f t+2*a₁ t*f₁ t+a t*f₂ t) t := by
  convert (ha₁.mul hf).add (ha.mul hf₁) using 1
  ring

def deSitterScale (t : ℝ) : ℝ := (1-t)⁻¹

theorem deSitterScale_pos {t : ℝ} (ht : t<1) : 0<deSitterScale t :=
  inv_pos.mpr (sub_pos.mpr ht)

theorem scale_first {t : ℝ} (ht : t<1) :
    HasDerivAt deSitterScale ((deSitterScale t)^2) t := by
  have H := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).inv
    ((sub_pos.mpr ht).ne')
  change HasDerivAt deSitterScale (-(0-1)/(1-t)^2) t at H
  convert H using 1
  simp [deSitterScale, inv_pow, one_div]

theorem scale_second {t : ℝ} (ht : t<1) :
    HasDerivAt (fun u => (deSitterScale u)^2) (2*(deSitterScale t)^3) t := by
  convert (scale_first ht).pow 2 using 1
  ring

theorem deSitter_tuned (p t f f₁ f₂ : ℝ) (ht : t<1) :
    let a := deSitterScale t
    a^3 * mode a (a^2) p 2 f f₁ f₂ =
      (2*a^3*f+2*a^2*f₁+a*f₂) + p^2*(a*f) := by
  intro a
  have h : a ≠ 0 := (deSitterScale_pos ht).ne'
  rw [conformal_mode_values a (a^2) (2*a^3) p 2 f f₁ f₂ h]
  have e : p^2+2*a^2-2*a^3/a=p^2 := by field_simp; ring
  rw [e]

#print axioms divergence_mode
#print axioms conformal_mode_values
#print axioms rescaled_second
#print axioms deSitter_tuned
end
end SAQG.Release.ConformalScalarKG
