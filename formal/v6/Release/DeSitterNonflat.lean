import Release.ConformalScalarKG
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Literal metric data for the curved scalar example. All Christoffel
coefficients are obtained from the conformal Lorentzian metric's explicit
diagonal inverse and partials. The checked Riemann component is nonzero. -/
namespace SAQG.Release.ConformalScalarKG
open Matrix
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 900000

def sign4 (i : Fin 4) : ℝ := if i=0 then -1 else 1

def metric4 (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i => sign4 i*a^2)

theorem metric_volume (a : ℝ) : Real.sqrt (-(metric4 a).det)=a^4 := by
  rw [metric4,Matrix.det_diagonal,Fin.prod_univ_four]
  have he : -((sign4 0*a^2)*(sign4 1*a^2)*(sign4 2*a^2)*(sign4 3*a^2)) = (a^4)^2 := by
    norm_num [sign4]
    ring
  rw [he,Real.sqrt_sq (show 0 ≤ a^4 by positivity)]

def inverseMetric4 (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i => sign4 i/a^2)

def metricPart (a a₁ : ℝ) (k i j : Fin 4) : ℝ :=
  if k=0 ∧ i=j then sign4 i*(2*a*a₁) else 0

def christoffel (a a₁ : ℝ) (i j k : Fin 4) : ℝ :=
  (∑ l : Fin 4, inverseMetric4 a i l *
    (metricPart a a₁ j l k + metricPart a a₁ k l j - metricPart a a₁ l j k))/2

theorem gamma101 (a a₁ : ℝ) (ha : a≠0) : christoffel a a₁ 1 0 1 = a₁/a := by
  norm_num [christoffel,inverseMetric4,metricPart,sign4,Matrix.diagonal_apply,Fin.sum_univ_four]
  field_simp

theorem curvature_products (a a₁ : ℝ) :
    (∑ l : Fin 4, (christoffel a a₁ 1 1 l*christoffel a a₁ l 0 0 -
      christoffel a a₁ 1 0 l*christoffel a a₁ l 1 0)) = 0 := by
  norm_num [christoffel,inverseMetric4,metricPart,sign4,Matrix.diagonal_apply,Fin.sum_univ_four]
  ring

def scalarPatchRiemann1010 (t : ℝ) : ℝ :=
  let a := deSitterScale
  let a₁ := fun u => (a u)^2;
  -deriv (fun u => christoffel (a u) (a₁ u) 1 0 1) t +
    (∑ l : Fin 4, (christoffel (a t) (a₁ t) 1 1 l*christoffel (a t) (a₁ t) l 0 0 -
      christoffel (a t) (a₁ t) 1 0 l*christoffel (a t) (a₁ t) l 1 0))

theorem patch_riemann1010 {t : ℝ} (ht : t<1) :
    scalarPatchRiemann1010 t = -(deSitterScale t)^2 := by
  have he : (fun u => christoffel (deSitterScale u) ((deSitterScale u)^2) 1 0 1)
        =ᶠ[𝓝 t] deSitterScale := by
    filter_upwards [gt_mem_nhds ht] with u hu
    have h : deSitterScale u≠0 := (deSitterScale_pos hu).ne'
    rw [gamma101 _ _ h]
    field_simp
  have hd := ((scale_first ht).congr_of_eventuallyEq he).deriv
  dsimp only [scalarPatchRiemann1010]
  rw [hd,curvature_products,add_zero]

theorem patch_genuinely_curved {t : ℝ} (ht : t<1) :
    scalarPatchRiemann1010 t ≠ 0 := by
  rw [patch_riemann1010 ht]
  exact neg_ne_zero.mpr (pow_ne_zero 2 (deSitterScale_pos ht).ne')

#print axioms metric_volume
#print axioms patch_genuinely_curved
end
end SAQG.Release.ConformalScalarKG
