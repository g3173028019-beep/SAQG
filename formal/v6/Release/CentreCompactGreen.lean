import Release.CentreFibreMeasure
import Release.RetardedWeakAssembly

/-! Geometric Green assembly against the actual compact-resolvent vector
measure, including its harmless zero extension at the reciprocal
endpoint. Any inference about a zero atom is deliberately unnecessary
here; this is the weak direct integral that does not need a first mass
moment or a scalar density of the centre mass. -/
namespace SAQG.Release.CentreFibreMeasure
open MeasureTheory Set
open SAQG.Release.RetardedDirectIntegral
open scoped Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def compactGreen (g : ℝ→X→E) (r : spectrum ℝ R) (x : X) : E :=
  if 0 < (r : ℝ) then g ((r:ℝ)⁻¹-1) x else 0

def geometricVectorGreen (g : ℝ→X→E) (u : H) (x : X) : E :=
  assemble (vectorMeasure R hR u) (compactGreen R g) x

omit [CompleteSpace H] in
theorem compact_coordinate_nonneg (hs : spectrum ℝ R ⊆ Icc 0 1)
    (r : spectrum ℝ R) (hr : 0 < (r:ℝ)) :
    0 ≤ (r:ℝ)⁻¹-1 := by
  rw [sub_nonneg,← one_div,le_div_iff₀ hr,one_mul]
  exact (hs r.2).2

theorem geometricVectorGreen_closed_future [TopologicalSpace X]
    (hs : spectrum ℝ R ⊆ Icc 0 1) (g : ℝ→X→E) (J : Set X)
    (hJ : IsClosed J) (hg : ∀ m ≥ 0, ∀ x ∉ J, g m x=0) (u : H) :
    tsupport (geometricVectorGreen R hR g u) ⊆ J := by
  apply assembly_closed_future _ J hJ
  intro x hx
  apply ae_of_all _
  intro r
  by_cases hr : 0 < (r:ℝ)
  · simpa only [compactGreen,ite_eq_left hr] using hg _ (compact_coordinate_nonneg R hs r hr) x hx
  · simp [compactGreen, hr]

theorem geometricVectorGreen_bound (hs : spectrum ℝ R ⊆ Icc 0 1)
    (g : ℝ→X→E) (u : H) (x : X) (C : ℝ) (hC : 0≤C)
    (hm : AEStronglyMeasurable (fun r => compactGreen R g r x) (vectorMeasure R hR u))
    (hb : ∀ m ≥ 0, ‖g m x‖≤C) :
    Integrable (fun r => compactGreen R g r x) (vectorMeasure R hR u) ∧
      ‖geometricVectorGreen R hR g u x‖≤‖u‖^2*C := by
  have he (r : spectrum ℝ R) : ‖compactGreen R g r x‖≤C := by
    by_cases hr : 0 < (r:ℝ)
    · simpa only [compactGreen,ite_eq_left hr] using hb _ (compact_coordinate_nonneg R hs r hr)
    · simp [compactGreen,hr,hC]
  obtain ⟨hi,hh⟩ := assembly_integrable_bound (compactGreen R g) x (fun _ => C)
    (integrable_const C) hm (ae_of_all _ he)
  exact ⟨hi,by simpa [geometricVectorGreen,smul_eq_mul,vectorMeasure_mass] using hh⟩

#print axioms geometricVectorGreen_closed_future
#print axioms geometricVectorGreen_bound
end
end SAQG.Release.CentreFibreMeasure
