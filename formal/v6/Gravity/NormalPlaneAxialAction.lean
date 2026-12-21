import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The proper-time axial metric and the actual area derivative before
the equal-normal-plane test. Only a first total derivative is discarded. -/
noncomputable section
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace SAQG.Full.Gravity.Section29

/-- Scalar contraction of the axial Ricci tensor for diag(-1,l²).
Its connection is Γ^t_zz=l*l', Γ^z_tz=l'/l. -/
theorem axial_metric_scalar_curvature
    {l lp : ℝ → ℝ} {t lpp : ℝ}
    (hl : HasDerivAt l (lp t) t) (hlp : HasDerivAt lp lpp t) (hn : l t ≠ 0) :
    let timeRicci := -deriv (fun s => lp s/l s) t - (lp t/l t)^2
    let longRicci := deriv (fun s => l s*lp s) t - (lp t)^2
    (-timeRicci) + longRicci/(l t)^2 = 2*lpp/l t := by
  dsimp
  have hD : HasDerivAt (fun s => l s*lp s) (lp t*lp t+l t*lpp) t := hl.mul hlp
  rw [(hlp.fun_div hl hn).deriv, hD.deriv]
  field_simp [hn]
  <;> ring

/-- Product rule for the discarded proper-time boundary term 2Xl'.
The active X slope is evaluated at the same dimensionless area r. -/
theorem axial_boundary_product
    {X lprime r : ℝ → ℝ} {t slope rate lpp : ℝ}
    (hX : HasDerivAt X slope (r t)) (hr : HasDerivAt r rate t)
    (hlp : HasDerivAt lprime lpp t) :
    HasDerivAt (fun s => 2*X (r s)*lprime s)
      (2*X (r t)*lpp+2*slope*rate*lprime t) t := by
  convert ((hX.comp t hr).const_mul 2).mul hlp using 1
  · funext y; simp only [Function.comp_apply, Pi.mul_apply]
  · simp only [Function.comp_apply]; ring

/-- Axial common-volume density after removing that boundary term,
computed without setting l=1; only the screen area is normalized. -/
theorem axial_reduced_time_density (X F Z l u v lpp : ℝ) (hl : l ≠ 0) :
    (2*X*lpp - (2*X*lpp+2*F*(2*v)*(l*u)) - l*Z*(2*v)^2)/l
      = -4*F*u*v-4*Z*v^2 := by
  field_simp [hl]
  <;> ring

/-- Same prepared area scale in both transverse directions: r=a².
This proves the 2rv factor instead of installing it as an independent rate. -/
theorem isotropic_screen_area_rate
    {a : ℝ → ℝ} {t v : ℝ} (ha : HasDerivAt a (a t*v) t) :
    HasDerivAt (fun s => a s*a s) (2*(a t*a t)*v) t := by
  convert ha.mul ha using 1 <;> ring

#print axioms axial_metric_scalar_curvature
#print axioms axial_boundary_product
#print axioms axial_reduced_time_density
#print axioms isotropic_screen_area_rate
end SAQG.Full.Gravity.Section29
