import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Asymptotics.Lemmas

namespace SAQG.Sections.Gravity.MaterialGramConnection
open Asymptotics Filter
open scoped Topology
noncomputable section
theorem scaled_response_derivative_and_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U Δ : ℝ→E}
    (dU : DifferentiableAt ℝ U 0)
    (H : Δ =ᶠ[𝓝 (0:ℝ)] (fun ε : ℝ=>ε • U ε)) :
    HasDerivAt Δ (U 0) 0 ∧ (fun ε : ℝ=> Δ ε - ε • U 0) =O[𝓝 (0:ℝ)] (fun ε : ℝ=>ε^2) := by
  have d : HasDerivAt (fun ε : ℝ => ε • U ε) (U 0) 0 := by
    change HasDerivAt ((id : ℝ→ℝ) • U) (U 0) (0:ℝ)
    simpa only [id_eq, one_smul, zero_smul, add_zero, zero_add]
      using (hasDerivAt_id (0:ℝ)).smul dU.hasDerivAt
  refine ⟨d.congr_of_eventuallyEq H,?_⟩
  have B : (fun ε : ℝ => U ε-U 0) =O[𝓝 (0:ℝ)] (fun ε : ℝ => ε) := by
    simpa only [sub_zero] using dU.isBigO_sub
  have Pen : (fun ε : ℝ => ε • (U ε-U 0)) =O[𝓝 (0:ℝ)] (fun ε : ℝ => ε^2) := by
    have R := Asymptotics.isBigO_refl (fun ε : ℝ => ε) (𝓝 (0:ℝ))
    simpa only [smul_eq_mul, pow_two] using R.smul B
  refine Pen.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [H] with ε hε
  rw [hε,smul_sub]

#print axioms scaled_response_derivative_and_quadratic
end
end SAQG.Sections.Gravity.MaterialGramConnection
