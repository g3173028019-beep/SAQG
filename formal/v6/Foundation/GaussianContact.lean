import Foundation.ContactAnalysis
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Actual two-dimensional shifted Gaussian contact

We compute the exact real overlap of the normalized Gaussian against
its finite dilation in the physical center plane. The measure is
Lebesgue dC₁ dC₂, the dilation carries the dimension-two Jacobian
half-density exp t, and s=|a|² is not a freely fitted coefficient.
-/

set_option autoImplicit false
namespace SAQG.Foundation.GaussianContact
open MeasureTheory Filter
open ContactAnalysis

noncomputable def packet (a₁ a₂ w : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.sqrt (2*Real.pi*w^2))⁻¹ *
    Real.exp (-((p.1-a₁)^2+(p.2-a₂)^2)/(4*w^2))

noncomputable def dilated (t : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp t * f (Real.exp t*p.1, Real.exp t*p.2)

noncomputable def correlation (a₁ a₂ w t : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, packet a₁ a₂ w p * dilated t (packet a₁ a₂ w) p

/-- Completing the square in one axis at a fixed dilation r is exact. -/
theorem squares_completed (x a r : ℝ) :
    (x-a)^2 + (r*x-a)^2 =
      (1+r^2)*(x - a*(1+r)/(1+r^2))^2 +
        a^2*(r-1)^2/(1+r^2) := by
  have h : 0 < 1+r^2 := by positivity
  field_simp
  ring

theorem one_dim_overlap {w : ℝ} (_hw : 0 < w) (a r : ℝ) :
    (∫ x : ℝ, Real.exp (-((x-a)^2 + (r*x-a)^2)/(4*w^2))) =
      Real.exp (-(a^2 * (r-1)^2/(1+r^2))/(4*w^2)) *
        Real.sqrt (Real.pi / ((1+r^2)/(4*w^2))) := by
  let m := a*(1+r)/(1+r^2)
  let c := (1+r^2)/(4*w^2)
  let k := (a^2*(r-1)^2/(1+r^2))/(4*w^2)
  have hp (x : ℝ) :
      -((x-a)^2 + (r*x-a)^2)/(4*w^2) = -k + -c*(x-m)^2 := by
    rw [squares_completed]
    dsimp [m,c,k]
    ring
  simp_rw [hp, Real.exp_add]
  rw [integral_const_mul]
  have hmp : MeasurePreserving (fun x : ℝ => x-m) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-m)
  have he : MeasurableEmbedding (fun x : ℝ => x-m) := by
    apply ((continuous_id.sub continuous_const : Continuous (fun x : ℝ => x-m)).measurable).measurableEmbedding
    intro x y h
    change x-m=y-m at h
    linarith
  rw [hmp.integral_comp he (fun x : ℝ => Real.exp (-c*x^2)), integral_gaussian]
  congr 2; dsimp [k,c]; ring

theorem correlation_explicit {w : ℝ} (hw : 0 < w) (a₁ a₂ t : ℝ) :
    correlation a₁ a₂ w t =
      sech t * Real.exp (-((a₁^2 + a₂^2)*(1-sech t))/(4*w^2)) := by
  let r := Real.exp t
  let q := (Real.sqrt (2*Real.pi*w^2))⁻¹
  let H := fun a x : ℝ => Real.exp (-((x-a)^2 + (r*x-a)^2)/(4*w^2))
  have hr : 0 < r := Real.exp_pos _
  have hpos : 0 < 1+r^2 := by positivity
  have hw2 : 4*w^2 ≠ 0 := by positivity
  have he (p : ℝ × ℝ) :
      packet a₁ a₂ w p * dilated t (packet a₁ a₂ w) p =
        (r*q^2) * (H a₁ p.1 * H a₂ p.2) := by
    unfold packet dilated
    dsimp [r,q,H]
    have split (u v : ℝ) : -(u+v)/(4*w^2) = -u/(4*w^2) + -v/(4*w^2) := by ring
    simp_rw [split, Real.exp_add]
    ring
  unfold correlation
  simp_rw [he]
  rw [integral_const_mul]
  change (r*q^2) * (∫ p : ℝ × ℝ, H a₁ p.1*H a₂ p.2 ∂((volume : Measure ℝ).prod volume)) = _
  rw [integral_prod_mul]
  have h1 := one_dim_overlap hw a₁ r
  have h2 := one_dim_overlap hw a₂ r
  change (r*q^2) * ((∫ x, H a₁ x) * ∫ x, H a₂ x) = _
  rw [show (∫ x, H a₁ x) = _ from h1, show (∫ x, H a₂ x) = _ from h2]
  let c := Real.pi / ((1+r^2)/(4*w^2))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm : q^2 = (2*Real.pi*w^2)⁻¹ := by
    dsimp [q]; rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hcosh : Real.cosh t = (1+r^2)/(2*r) := by
    rw [Real.cosh_eq, Real.exp_neg]
    dsimp [r]
    field_simp
    ring
  have hsech : sech t = 2*r/(1+r^2) := by unfold sech; rw [hcosh, inv_div]
  have hratio : (r-1)^2/(1+r^2) = 1-sech t := by
    rw [hsech]
    field_simp
    ring
  have hSq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
  have hfactor : (r*q^2)*c = sech t := by
    rw [hnorm,hsech]
    dsimp [c]
    field_simp
    ring
  have hexp :
    -(a₁^2*(r-1)^2/(1+r^2))/(4*w^2) + -(a₂^2*(r-1)^2/(1+r^2))/(4*w^2) =
    -((a₁^2 + a₂^2)*(1-sech t))/(4*w^2) := by
    rw [← hratio]
    ring
  change (r*q^2) *
    ((Real.exp (-(a₁^2*(r-1)^2/(1+r^2))/(4*w^2))*Real.sqrt c) *
     (Real.exp (-(a₂^2*(r-1)^2/(1+r^2))/(4*w^2))*Real.sqrt c)) = _
  rw [show ∀ (x y p c' : ℝ), p*((x*c')*(y*c')) = (p*(c'*c'))*(x*y) from by intros; ring]
  rw [hSq,hfactor,← Real.exp_add,hexp]

/-- At zero dilation the two packets are equal; the explicit physical
Gaussian is normalized on the plane. -/
theorem packet_normalized {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    (∫ p : ℝ × ℝ, (packet a₁ a₂ w p)^2) = 1 := by
  have h := correlation_explicit hw a₁ a₂ 0
  simpa [correlation, dilated, sech, pow_two] using h

end SAQG.Foundation.GaussianContact
