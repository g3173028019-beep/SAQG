import Gravity.IntrinsicKuhnAngle
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A scale-independent strict signed-angle branch holds on a uniform
closed tube around any compact set of registered strict length arrays.
This controls derivatives of the actual length-to-defect function there;
it does not assert that stars outside this chart share its registration. -/
namespace SAQG.Sections.Gravity.IntrinsicKuhnAngle
open Set Filter AffineStar Metric
open scoped Topology ContDiff
noncomputable section

def strictLengthDomain : Set Lengths := {L | Strict L}

theorem isOpen_strictLengthDomain : IsOpen strictLengthDomain :=
  isOpen_iff_mem_nhds.mpr (fun _ h => strict_open_neighborhood h)

theorem compact_strict_angle_tube {K : Set Lengths} (hK : IsCompact K)
    (hStrict : K ⊆ strictLengthDomain) :
    ∃ δ : ℝ, 0<δ ∧ cthickening δ K ⊆ strictLengthDomain ∧
      ∀ j : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ L∈cthickening δ K,
        ‖iteratedFDeriv ℝ j defect L‖≤C := by
  obtain ⟨δ,hδ,hs⟩ := hK.exists_cthickening_subset_open isOpen_strictLengthDomain hStrict
  refine ⟨δ,hδ,hs,?_⟩
  intro j
  have hD : ContinuousOn (iteratedFDeriv ℝ j defect) (cthickening δ K) := by
    intro L hL
    have hSmooth : ContDiffAt ℝ j defect L := defect_smooth_at L (hs hL) j
    exact (hSmooth.continuousAt_iteratedFDeriv (k:=j) le_rfl).continuousWithinAt
  obtain ⟨C,hC⟩ := hK.cthickening.bddAbove_image hD.norm
  exact ⟨max C 0,le_max_right _ _,fun L hL => (hC (mem_image_of_mem _ hL)).trans (le_max_left _ _)⟩

theorem finite_reference_strict_angle_tubes {ι : Type} [Finite ι]
    (ref : ι → Lengths) (hRef : ∀ i, Strict (ref i)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ j : ℕ, ∃ C : ℝ, 0≤C ∧
      ∀ i L, dist L (ref i)≤δ → Strict L ∧ ‖iteratedFDeriv ℝ j defect L‖≤C := by
  have hK : IsCompact (range ref) := (finite_range ref).isCompact
  have hs : range ref ⊆ strictLengthDomain := by
    rintro _ ⟨i,rfl⟩
    exact hRef i
  obtain ⟨δ,hδ,hι,hb⟩ := compact_strict_angle_tube hK hs
  refine ⟨δ,hδ,?_⟩
  intro j
  obtain ⟨C,hC,hM⟩ := hb j
  refine ⟨C,hC,?_⟩
  intro i L hL
  have hN : L∈cthickening δ (range ref) :=
    closedBall_subset_cthickening (mem_range_self i) δ hL
  exact ⟨hι hN,hM L hN⟩

end
end SAQG.Sections.Gravity.IntrinsicKuhnAngle
