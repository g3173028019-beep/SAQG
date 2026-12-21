import Foundation.WessZuminoBox
import Mathlib.Analysis.Calculus.MeanValue

/-! A relative-homotopy consequence of the verified local WZ
variation. This is not global extension-independence: a C² homotopy
of the two extensions fixing their boundary is supplied explicitly. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem stationary_current_parameter_zero (U : SmoothSU3 VariationChart)
    (x : Space3) (r : ℝ) (hf : ∀ t : ℝ, U.field (t,x) = U.field (0,x)) :
    current U (r,x) variationBasis = 0 := by
  have hd : HasDerivAt (fun t : ℝ => (t,x)) variationBasis r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
  have hU := ((U.smooth.differentiable (by decide) (r,x)).hasFDerivAt).comp_hasDerivAt r hd
  change HasDerivAt (fun t : ℝ => U.field (t,x)) (dM U.field (r,x) variationBasis) r at hU
  have he : (fun t : ℝ => U.field (t,x)) = fun _ => U.field (0,x) := funext hf
  rw [he] at hU
  have hz : dM U.field (r,x) variationBasis = 0 := hU.unique (hasDerivAt_const r _)
  simp [current,hz]

theorem stationary_faceCurrent_zero (U : SmoothSU3 VariationChart) (x : Space3)
    (r : ℝ) (i : Fin 3) (hf : ∀ t : ℝ, U.field (t,x) = U.field (0,x)) :
    faceCurrent U r i x = 0 := by
  unfold faceCurrent cartanDensity
  rw [stationary_current_parameter_zero U x r hf]
  simp [cartan]

/-- The tangential boundary field on both faces of each coordinate
direction is independent of the homotopy coordinate. -/
def FixedBoxBoundary (U : SmoothSU3 VariationChart) (a b : Space3) : Prop :=
  ∀ (i : Fin 3) (x : Fin 2 → ℝ), x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
    (∀ t : ℝ, U.field (t,Fin.insertNth i (a i) x) = U.field (0,Fin.insertNth i (a i) x)) ∧
    (∀ t : ℝ, U.field (t,Fin.insertNth i (b i) x) = U.field (0,Fin.insertNth i (b i) x))

theorem fixedBoxBoundary_flux_zero (U : SmoothSU3 VariationChart) (r : ℝ) (a b : Space3)
    (hf : FixedBoxBoundary U a b) : boundaryFlux U r a b = 0 := by
  unfold boundaryFlux
  apply Finset.sum_eq_zero
  intro i _
  let s := Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  have hi (c : ℝ) (h : ∀ x ∈ s, ∀ t : ℝ,
      U.field (t,Fin.insertNth i c x) = U.field (0,Fin.insertNth i c x)) :
      (∫ x in s, faceCurrent U r i (Fin.insertNth i c x)) = 0 := by
    calc
      _ = ∫ _ in s, (0 : ℂ) :=
        setIntegral_congr_fun measurableSet_Icc (fun x hx =>
          stationary_faceCurrent_zero U _ r i (h x hx))
      _ = 0 := by simp
  rw [hi (a i) (fun x hx => (hf i x hx).1),hi (b i) (fun x hx => (hf i x hx).2),sub_zero]

/-- A particular smooth homotopy of extension fields with boundary
held fixed leaves the trace-cube term unchanged. Existence of such a
homotopy or equality modulo quantized periods is not assumed/proved. -/
theorem boxWZ_constant_of_fixed_boundary (U : SmoothSU3 VariationChart) (a b : Space3)
    (hab : a ≤ b) (hf : FixedBoxBoundary U a b) (r t : ℝ) :
    boxWZ U a b r = boxWZ U a b t := by
  have hD (u : ℝ) := boxWZ_hasDerivAt U a b hab u
  apply is_const_of_deriv_eq_zero (fun u => (hD u).differentiableAt) _ r t
  intro u
  rw [(hD u).deriv,fixedBoxBoundary_flux_zero U u a b hf,mul_zero]

end SAQG.Foundation.WessZumino
