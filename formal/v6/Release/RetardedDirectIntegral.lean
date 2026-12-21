import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Support

/-! Retarded fibre assembly with genuine Bochner integration.
A geometric future is an explicitly supplied closed set containing every
scalar fibre response. No Green-function existence is encoded as an axiom. -/
namespace SAQG.Release.RetardedDirectIntegral
open MeasureTheory Filter Set Function
open scoped Topology
noncomputable section

variable {A X E Y : Type*} [MeasurableSpace A] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def assemble (μ : Measure A) (u : A → X → E) (x : X) : E := ∫ r, u r x ∂μ

omit [TopologicalSpace X] [CompleteSpace E] in
theorem assembly_integrable_bound {μ : Measure A} (u : A → X → E) (x : X)
    (b : A → ℝ) (hb : Integrable b μ) (hm : AEStronglyMeasurable (fun r => u r x) μ)
    (h : ∀ᵐ r ∂μ, ‖u r x‖ ≤ b r) :
    Integrable (fun r => u r x) μ ∧ ‖assemble μ u x‖ ≤ ∫ r, b r ∂μ :=
  ⟨hb.mono' hm h, norm_integral_le_of_norm_le hb h⟩

omit [TopologicalSpace X] [CompleteSpace E] in
theorem assembly_cutoffs {μ : Measure A} (u : A → X → E) (x : X)
    (b : A → ℝ) (hb : Integrable b μ) (hm : AEStronglyMeasurable (fun r => u r x) μ)
    (h : ∀ᵐ r ∂μ, ‖u r x‖ ≤ b r) (s : ℕ → Set A)
    (hs : ∀ n, MeasurableSet (s n)) (he : ∀ᵐ r ∂μ, ∀ᶠ n in atTop, r ∈ s n) :
    Tendsto (fun n => ∫ r in s n, u r x ∂μ) atTop (𝓝 (assemble μ u x)) := by
  simp only [assemble, ← integral_indicator (hs _)]
  refine tendsto_integral_of_dominated_convergence b
    (fun n => hm.indicator (hs n)) hb ?_ ?_
  · intro n
    filter_upwards [h] with r hr
    by_cases H : r ∈ s n
    · simpa [H] using hr
    · simpa [H] using (norm_nonneg (u r x)).trans hr
  · filter_upwards [he] with r hr
    apply tendsto_const_nhds.congr'
    filter_upwards [hr] with n hn
    simp [hn]

omit [CompleteSpace E] in
theorem assembly_closed_future {μ : Measure A} (u : A → X → E) (J : Set X)
    (hJ : IsClosed J) (h : ∀ x ∉ J, ∀ᵐ r ∂μ, u r x = 0) :
    tsupport (assemble μ u) ⊆ J := by
  apply closure_minimal _ hJ
  intro x hx
  by_contra H
  have he : (fun r => u r x) =ᵐ[μ] (fun _ => (0 : E)) := h x H
  exact hx ((integral_congr_ae he).trans (by simp))

omit [TopologicalSpace X] in
theorem assembly_projection {μ : Measure A} (u : A → X → E) (x : X)
    (L : E →L[ℝ] Y) (h : Integrable (fun r => u r x) μ) :
    L (assemble μ u x) = assemble μ (fun r x => L (u r x)) x :=
  (L.integral_comp_comm h).symm

theorem assembly_weak_equation {μ : Measure A} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : A → E) (j : A → F) (P : E →L[ℝ] Y) (Q : F →L[ℝ] Y)
    (hu : Integrable u μ) (hj : Integrable j μ)
    (h : ∀ᵐ r ∂μ, P (u r) = Q (j r)) :
    P (∫ r, u r ∂μ) = Q (∫ r, j r ∂μ) := by
  rw [← P.integral_comp_comm hu, ← Q.integral_comp_comm hj]
  exact integral_congr_ae h

#print axioms assembly_integrable_bound
#print axioms assembly_cutoffs
#print axioms assembly_closed_future
#print axioms assembly_projection
#print axioms assembly_weak_equation
end
end SAQG.Release.RetardedDirectIntegral
