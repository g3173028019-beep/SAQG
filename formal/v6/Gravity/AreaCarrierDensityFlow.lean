import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The actual three-label Jacobian and the evolution of the original
conserved line measure, §26 lines 7354–7368. Normal-time and material-
line directional jets use the same positive orientation Jacobian. -/
open Matrix
open scoped Matrix
noncomputable section
namespace SAQG.Gravity.AreaCarrier
set_option maxHeartbeats 1600000

abbrev LabelJacobian := Matrix (Fin 3) (Fin 3) ℝ

/-- The proper oriented volume derivative. `B` is the Eulerian spatial
velocity gradient: the fully differentiated transport law is `A'=B*A`. -/
theorem actual_three_label_jacobi_at (A : ℝ → LabelJacobian) (t : ℝ) (B : LabelJacobian)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) ((B*A t) i j) t) :
    HasDerivAt (fun s => (A s).det) (B.trace*(A t).det) t := by
  have h := (((hA 0 0).fun_mul (hA 1 1)).fun_mul (hA 2 2)).fun_add
    ((((hA 0 1).fun_mul (hA 1 2)).fun_mul (hA 2 0)).fun_add
    (((hA 0 2).fun_mul (hA 1 0)).fun_mul (hA 2 1)))
  have h' := (((hA 0 2).fun_mul (hA 1 1)).fun_mul (hA 2 0)).fun_add
    ((((hA 0 1).fun_mul (hA 1 0)).fun_mul (hA 2 2)).fun_add
    (((hA 0 0).fun_mul (hA 1 2)).fun_mul (hA 2 1)))
  convert h.fun_sub h' using 1
  · ext s
    rw [Matrix.det_fin_three]
    ring
  · simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three,Matrix.det_fin_three,Matrix.mul_apply]
    ring

/-- Same determinant, actual positive `log D`, no independent trace
formula for `D` is assumed. -/
theorem actual_label_expansion_log (A : ℝ → LabelJacobian) (t : ℝ) (B : LabelJacobian)
    (hJ : 0<(A t).det)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) ((B*A t) i j) t) :
    HasDerivAt (fun s => Real.log (A s).det) B.trace t := by
  have H : HasDerivAt (fun s => Real.log (A s).det)
      ((A t).det⁻¹*(B.trace*(A t).det)) t :=
    by
      have hh := HasDerivAt.comp t (Real.hasDerivAt_log hJ.ne') (actual_three_label_jacobi_at A t B hA)
      simpa only [Function.comp_def] using hh
  have he : (A t).det⁻¹*(B.trace*(A t).det)=B.trace := by field_simp [hJ.ne']
  rwa [he] at H

/-- The original weighted line measure pulled back by the actual positive
label Jacobian, not a second additive internal tension. -/
def transportedRibbonDensity (T n lam : ℝ) (A : LabelJacobian) : ℝ := T*n*lam/A.det

/-- Lagrangian time derivative of `r`, with direct `lambda` evolution.
Adding `r tr B` is the Eulerian flux-divergence conversion. -/
theorem actual_ribbon_density_source (A : ℝ → LabelJacobian) (lam : ℝ→ℝ)
    (T n t alpha : ℝ) (B : LabelJacobian) (hJ : 0<(A t).det)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) ((B*A t) i j) t)
    (hl : HasDerivAt lam (-alpha*lam t) t) :
    HasDerivAt (fun s => transportedRibbonDensity T n (lam s) (A s))
      (-alpha*transportedRibbonDensity T n (lam t) (A t)-
        B.trace*transportedRibbonDensity T n (lam t) (A t)) t := by
  have hd := actual_three_label_jacobi_at A t B hA
  have hh := (hl.const_mul (T*n)).fun_div hd hJ.ne'
  change HasDerivAt (fun s => transportedRibbonDensity T n (lam s) (A s)) _ t at hh
  convert hh using 1
  simp only [transportedRibbonDensity]
  field_simp [hJ.ne']

/-- The label coordinate derivative along a ribbon of `T n₀/D` is the
negative trace correction. The line label weight has exactly zero line
derivative; the chart preserves transverse labels. -/
theorem actual_ribbon_line_weight_derivative (A : ℝ → LabelJacobian)
    (T n ell : ℝ) (B : LabelJacobian) (hJ : 0<(A ell).det)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) ((B*A ell) i j) ell) :
    HasDerivAt (fun s => (T*n)/(A s).det) (-B.trace*((T*n)/(A ell).det)) ell := by
  have hd := actual_three_label_jacobi_at A ell B hA
  convert ((hasDerivAt_const ell (T*n)).div hd hJ.ne') using 1
  field_simp
  ring

/-- Actual physical current cancellation under the regular label chart.
`w` is the pushforward of the line-coordinate vector `∂_ell` and `B`
is its spatial gradient. `material` is differentiation of the scalar
line weight along this same vector, and `divergence` of the product is
computed by the scalar-vector product rule. No boundary flux is claimed
at endpoints, where the regular endpoint-free coordinate is absent. -/
theorem actual_ribbon_end_constraint_at (A : ℝ → LabelJacobian)
    (T n ell : ℝ) (B : LabelJacobian) (hJ : 0<(A ell).det)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) ((B*A ell) i j) ell) :
    deriv (fun s => (T*n)/(A s).det) ell + ((T*n)/(A ell).det)*B.trace=0 := by
  rw [(actual_ribbon_line_weight_derivative A T n ell B hJ hA).deriv]
  ring

/-- Exact ordinary source term after converting the Lagrangian derivative
by the actual velocity expansion. -/
theorem actual_ribbon_eulerian_density_at (A : ℝ → LabelJacobian) (lam : ℝ→ℝ)
    (T n t alpha : ℝ) (B : LabelJacobian) (hJ : 0<(A t).det)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) ((B*A t) i j) t)
    (hl : HasDerivAt lam (-alpha*lam t) t) :
    deriv (fun s => transportedRibbonDensity T n (lam s) (A s)) t+
      transportedRibbonDensity T n (lam t) (A t)*B.trace=
      -alpha*transportedRibbonDensity T n (lam t) (A t) := by
  rw [(actual_ribbon_density_source A lam T n t alpha B hJ hA hl).deriv]
  ring

#print axioms actual_three_label_jacobi_at
#print axioms actual_label_expansion_log
#print axioms actual_ribbon_density_source
#print axioms actual_ribbon_line_weight_derivative
#print axioms actual_ribbon_end_constraint_at
#print axioms actual_ribbon_eulerian_density_at

end SAQG.Gravity.AreaCarrier
