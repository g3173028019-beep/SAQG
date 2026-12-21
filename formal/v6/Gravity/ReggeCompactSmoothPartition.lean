import Gravity.AffineStar
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.MetricSpace.Thickening

/-! A genuine finite nonnegative smooth partition for the source's
compact physical coordinate patch, restricted from a supplied open
cover of admissible charts. No bounded-overlap factor is needed in
the separate common-sample discrete packing argument. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Metric AffineStar
open scoped BigOperators ContDiff Manifold
noncomputable section
set_option maxHeartbeats 850000

theorem compact_coordinate_smooth_partition {J : Type} (K : Set Coord) (hK : IsCompact K)
    (U : J→Set Coord) (hOpen : ∀ j,IsOpen (U j)) (hCover : K⊆⋃ j,U j) :
    ∃ s : Finset J,∃ ρ : s→Coord→ℝ,
      (∀ j,ContDiff ℝ ∞ (ρ j)) ∧ (∀ j x,0≤ρ j x) ∧
      (∀ x∈K,∑ j : s,ρ j x=1) ∧ (∀ j,tsupport (ρ j)⊆U j.1) := by
  classical
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hOpen hCover
  have hCover' : K⊆⋃ j : s,U j.1 := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hj',hxU⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j,hj'⟩,hxU⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,Coord)) hK.isClosed
    (fun j : s => U j.1) (fun j => hOpen j.1) hCover'
  refine ⟨s,(fun j x => ρ j x),(fun j => (ρ j).contMDiff.contDiff), (fun j x => ρ.nonneg j x),?_,hρ⟩
  intro x hx
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx

theorem compact_coordinate_localize_test {J : Type} [Fintype J]
    (K : Set Coord) (φ : Coord→ℝ) (ρ : J→Coord→ℝ) (U : J→Set Coord)
    (hφ : ContDiff ℝ ∞ φ) (hφK : tsupport φ⊆K)
    (hsmooth : ∀ j,ContDiff ℝ ∞ (ρ j))
    (hpartition : ∀ x∈K,∑ j : J,ρ j x=1) (hU : ∀ j,tsupport (ρ j)⊆U j) :
    (∀ j,ContDiff ℝ ∞ (fun x => ρ j x*φ x)) ∧
      (∀ j,tsupport (fun x => ρ j x*φ x)⊆U j) ∧
      (∀ x,(∑ j : J,ρ j x*φ x)=φ x) := by
  refine ⟨fun j => (hsmooth j).mul hφ,fun j => tsupport_mul_subset_left.trans (hU j),?_⟩
  intro x
  by_cases hx : x∈K
  · rw [←Finset.sum_mul,hpartition x hx,one_mul]
  · have hz : φ x=0 := by
      by_contra hn
      exact hx (hφK (subset_tsupport _ hn))
    simp only [hz,mul_zero,Finset.sum_const_zero]

theorem compact_localized_tests_uniform_chart_margin {J : Type} [Fintype J]
    (φ : Coord→ℝ) (ρ : J→Coord→ℝ) (U : J→Set Coord)
    (hφ : HasCompactSupport φ) (hOpen : ∀ j,IsOpen (U j))
    (hU : ∀ j,tsupport (fun x => ρ j x*φ x)⊆U j) :
    ∃ ε : ℝ,0<ε ∧ ∀ j,cthickening ε (tsupport (fun x => ρ j x*φ x))⊆U j := by
  classical
  have hc (j : J) : IsCompact (tsupport (fun x => ρ j x*φ x)) :=
    hφ.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right
  choose ε hε hSub using (fun j => (hc j).exists_cthickening_subset_open (hOpen j) (hU j))
  by_cases hn : Nonempty J
  · obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset J) ε ⟨hn.some,Finset.mem_univ _⟩
    exact ⟨ε j,hε j,fun i => (cthickening_mono (hj i (Finset.mem_univ _)) _).trans (hSub i)⟩
  · exact ⟨1,by norm_num,fun j => (hn ⟨j⟩).elim⟩

#print axioms compact_coordinate_smooth_partition
#print axioms compact_coordinate_localize_test
#print axioms compact_localized_tests_uniform_chart_margin
end
end SAQG.Sections.Gravity.ReggeInterpolation
