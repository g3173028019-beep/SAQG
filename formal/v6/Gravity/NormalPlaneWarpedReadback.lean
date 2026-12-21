import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Coordinate-line derivatives behind the exact metric jet: the conformal
factor is exp(2σ), not independent jet entries for g; the screen is rγ.
The normal-coordinate zeroes are first γ derivatives, not a restriction
on Gaussian curvature or the mixed second axial derivatives. -/
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace SAQG.Full.Gravity.Section29

theorem conformal_axial_component_derivative {sigma : ℝ → ℝ} {t dk : ℝ}
    (hs : HasDerivAt sigma dk t) :
    HasDerivAt (fun x => -Real.exp (2*sigma x))
      (-2*Real.exp (2*sigma t)*dk) t := by
  have h := ((hs.const_mul 2).exp).neg
  convert h using 1
  ring

theorem conformal_axial_component_second {sigma sigmaK : ℝ → ℝ} {t dl dlk : ℝ}
    (hs : HasDerivAt sigma dl t) (hsk : HasDerivAt sigmaK dlk t) :
    HasDerivAt (fun x => -2*Real.exp (2*sigma x)*sigmaK x)
      (-2*Real.exp (2*sigma t)*(dlk+2*dl*sigmaK t)) t := by
  have he := (hs.const_mul 2).exp
  have h := (he.const_mul (-2)).mul hsk
  convert h using 1
  ring

theorem scaled_screen_component_derivative
    {r gamma : ℝ → ℝ} {t rK gammaK : ℝ}
    (hr : HasDerivAt r rK t) (hg : HasDerivAt gamma gammaK t) (hn : gammaK=0) :
    HasDerivAt (fun x => r x*gamma x) (rK*gamma t) t := by
  have h : HasDerivAt (fun x => r x*gamma x) (rK*gamma t+r t*gammaK) t := hr.mul hg
  rw [hn,mul_zero,add_zero] at h
  exact h

theorem scaled_screen_component_second
    {r rK gamma gammaK : ℝ → ℝ} {t rL rLK gammaL gammaLK : ℝ}
    (hr : HasDerivAt r rL t) (hrk : HasDerivAt rK rLK t)
    (hg : HasDerivAt gamma gammaL t) (hgk : HasDerivAt gammaK gammaLK t)
    (hn1 : gammaL=0) (hn2 : gammaK t=0) :
    HasDerivAt (fun x => rK x*gamma x+r x*gammaK x)
      (rLK*gamma t+r t*gammaLK) t := by
  convert (hrk.mul hg).add (hr.mul hgk) using 1
  rw [hn1,hn2]
  ring

open Filter Topology

/-- A continuous positive-area solution stays within the nondegenerate
warp branch on a smaller neighborhood, while the null factor exp(2σ)
is always positive. This does not assert an unrestricted Einstein Cauchy theorem. -/
theorem regular_warp_smaller_neighborhood {M : Type*} [TopologicalSpace M]
    {r sigma : M → ℝ} {p : M} (hc : ContinuousAt r p) (h : 0 < r p) :
    ∀ᶠ q in 𝓝 p, 0 < r q ∧ 0 < Real.exp (2*sigma q) := by
  have hr : ∀ᶠ q in 𝓝 p, 0 < r q := hc.eventually (lt_mem_nhds h)
  filter_upwards [hr] with x hx
  exact ⟨hx,Real.exp_pos _⟩

#print axioms regular_warp_smaller_neighborhood
#print axioms conformal_axial_component_derivative
#print axioms conformal_axial_component_second
#print axioms scaled_screen_component_derivative
#print axioms scaled_screen_component_second
end SAQG.Full.Gravity.Section29
