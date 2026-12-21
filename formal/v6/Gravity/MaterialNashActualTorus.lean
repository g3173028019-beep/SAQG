import Gravity.MaterialNashTorusRapid
import Gravity.MaterialNashTorusReal

/-! The actual normalized fourfold auxiliary torus used to study the
smooth-tame regularity argument of SAQG §9. Fourier smoothing preserves
reality and controls every grade for genuinely smooth input. Neither
the nonlinear right inverse nor the Nash–Moser iteration is asserted. -/
noncomputable section
open UnitAddTorus
open scoped Topology ContDiff ComplexConjugate
namespace SAQG.Sections.Gravity.MaterialNash

theorem actual_four_torus_classical_smoothing
    (f : C(Torus (Fin 4),ℂ)) (S : ContDiff ℝ ∞ (torusLift f))
    (R : ∀ x,conj (f x)=f x) (a b N : ℕ) :
    ContDiff ℝ ∞ (torusLift (torusSmoothCutoff N f)) ∧
    (∀ x,conj (torusSmoothCutoff N f x)=torusSmoothCutoff N f x) ∧
    torusGrade (a+b) (torusSmoothCutoff N f) ≤ (1+(N:ℝ))^b*torusGrade a f ∧
    torusGrade a (f-torusSmoothCutoff N f) ≤ torusGrade (a+b) f/(1+(N:ℝ))^b ∧
    ∀ x, ‖iteratedFDeriv ℝ a (torusLift (f-torusSmoothCutoff N f)) x‖ ≤
      (2*Real.pi)^a*(torusGrade (a+b) f/(1+(N:ℝ))^b) := by
  have H := actual_classical_torus_has_all_spectral_grades (d:=3) f S
  exact ⟨(actual_torus_rapid_classically_smooth _ (torus_cutoff_preserves_rapid N f H)).1,
    actual_torus_cutoff_preserves_real f R N,
    actual_torus_smoothing_gain a b N f H,
    actual_torus_smoothing_error a b N f H,
    fun x=>(actual_torus_smoothing_classical_error a b N f H x).2⟩

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.actual_four_torus_classical_smoothing
