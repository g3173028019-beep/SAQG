import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Measure transport interface for both physical coordinate branches
of the actual §27 weld. A literal positive chart density satisfying
the signed-Jacobian absolute-value identity transports exactly, as a
measure equality, on an explicitly restricted patch. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen

theorem actual_chart_pushforward_withDensity_by_Jacobian
    (S : Set (ℝ×ℝ)) (hS : MeasurableSet S)
    (f : (ℝ×ℝ)→(ℝ×ℝ)) (hf : Measurable f) (hi : Set.InjOn f S)
    (D : (ℝ×ℝ)→(ℝ×ℝ)→L[ℝ](ℝ×ℝ))
    (hd : ∀ x∈S, HasFDerivWithinAt f (D x) S x)
    (ρ σ : (ℝ×ℝ)→ℝ≥0∞)
    (hρ : ∀ x∈S, ρ x=ENNReal.ofReal |(D x).det| * σ (f x)) :
    Measure.map f ((volume.restrict S).withDensity ρ) =
      (volume.restrict (f '' S)).withDensity σ := by
  ext B hB
  rw [Measure.map_apply hf hB, withDensity_apply _ (hf hB),
    Measure.restrict_restrict (hf hB), withDensity_apply _ hB, Measure.restrict_restrict hB]
  have him : f '' (f ⁻¹' B ∩ S) = B ∩ f '' S := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hxS⟩,rfl⟩
      exact ⟨hx,⟨x,hxS,rfl⟩⟩
    · rintro ⟨hy,⟨x,hx,rfl⟩⟩
      exact ⟨x,⟨hy,hx⟩,rfl⟩
  rw [←him, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ((hf hB).inter hS)
    (fun x hx=>(hd x hx.2).mono inter_subset_right) (hi.mono inter_subset_right)]
  exact setLIntegral_congr_fun ((hf hB).inter hS) (fun x hx=>hρ x hx.2)

#print axioms actual_chart_pushforward_withDensity_by_Jacobian
end SAQG.Full.Gravity.ProductScreen
