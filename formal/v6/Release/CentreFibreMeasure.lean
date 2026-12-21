import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Literal finite scalar spectral measures of the physical centre resolvent.
The measure here is a vector-state spectral measure of the corrected
three-channel operator; it must not be identified with the record input
measure ν=F N. -/
namespace SAQG.Release.CentreFibreMeasure
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ENNReal CompactlySupported
noncomputable section
set_option maxHeartbeats 2200000

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)

def evalSpectrum (f : C(spectrum ℝ R, ℝ)) : H →L[ℂ] H := cfcHom hR f

theorem evalSpectrum_pos (f : C(spectrum ℝ R, ℝ)) (hf : ∀ r, 0 ≤ f r) :
    (evalSpectrum R hR f).IsPositive := by
  let g : C(spectrum ℝ R, ℝ) :=
    ⟨fun r => Real.sqrt (f r), Real.continuous_sqrt.comp f.continuous⟩
  have he : f = star g * g := by
    ext r
    change f r = Real.sqrt (f r) * Real.sqrt (f r)
    rw [Real.mul_self_sqrt (hf r)]
  unfold evalSpectrum
  rw [he, map_mul, map_star]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

def vectorFunctional (u : H) : C_c(spectrum ℝ R, ℝ) →ₚ[ℝ] ℝ where
  toFun f := (inner ℂ u (evalSpectrum R hR f.toContinuousMap u)).re
  map_add' f g := by
    change (inner ℂ u (evalSpectrum R hR (f.toContinuousMap+g.toContinuousMap) u)).re = _
    simp [evalSpectrum, inner_add_right]
  map_smul' r f := by
    change (inner ℂ u (evalSpectrum R hR (r • f.toContinuousMap) u)).re = _
    simp [evalSpectrum, inner_smul_right_eq_smul]
  monotone' f g hfg := by
    have hp := evalSpectrum_pos R hR (g.toContinuousMap-f.toContinuousMap)
      (fun r => sub_nonneg.mpr (hfg r))
    have h := hp.re_inner_nonneg_right u
    change (inner ℂ u (evalSpectrum R hR g.toContinuousMap u)).re ≥
      (inner ℂ u (evalSpectrum R hR f.toContinuousMap u)).re
    exact sub_nonneg.mp (by simpa [evalSpectrum, inner_sub_right] using h)

def vectorMeasure (u : H) : Measure (spectrum ℝ R) :=
  RealRMK.rieszMeasure (vectorFunctional R hR u)

instance (u : H) : IsFiniteMeasure (vectorMeasure R hR u) := by
  unfold vectorMeasure
  infer_instance

theorem vectorMeasure_integral (u : H) (f : C(spectrum ℝ R, ℝ)) :
    (∫ r, f r ∂vectorMeasure R hR u) = (inner ℂ u (evalSpectrum R hR f u)).re := by
  exact RealRMK.integral_rieszMeasure (vectorFunctional R hR u)
    (⟨f, HasCompactSupport.of_compactSpace f⟩ : C_c(spectrum ℝ R, ℝ))

theorem vectorMeasure_mass (u : H) :
    (vectorMeasure R hR u).real univ = ‖u‖^2 := by
  have h := vectorMeasure_integral R hR u 1
  simpa [evalSpectrum, integral_const, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h

theorem vectorMeasure_resolvent_moment (u : H) :
    (∫ r : spectrum ℝ R, (r : ℝ) ∂vectorMeasure R hR u) = (inner ℂ u (R u)).re := by
  simpa [evalSpectrum] using vectorMeasure_integral R hR u
    ((ContinuousMap.id ℝ).restrict (spectrum ℝ R))

end General

#print axioms vectorMeasure_integral
#print axioms vectorMeasure_mass
#print axioms vectorMeasure_resolvent_moment
end
end SAQG.Release.CentreFibreMeasure
