import Atlas8Mesh

/-! §8. Recover positive collar width from compact support inside a
fixed open subpatch of the physical conforming meshes. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes GeodesicBVP
open scoped BigOperators Topology ContDiff
noncomputable section
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {φ : Coord→ℝ}

/-- Ordinary open patch version. No quantitative clearance is specified. -/
theorem interior_conforming_tail_of_open_patch
    (compact : HasCompactSupport φ) (V : Set Coord) (op : IsOpen V) (inside : tsupport φ⊆V)
    (mesh : ∀ᶠ n in atTop, V⊆R.domain n ∧
      (∀ v w x,x∈(R.cell n v).S.physicalSimplex→x∈(R.cell n w).S.physicalSimplex→
        x∈convexHull ℝ (Set.range (R.cell n v).S.vertex∩Set.range (R.cell n w).S.vertex)) ∧
      (∀ f : E n,Disjoint V
        ((((R.cell n ((R.face n).occurrence (.inr f)).1).S).boundaryProperParam ((R.face n).occurrence (.inr f)).2).embed '' solid 3))) :
    InteriorConformingTail R φ := by
  obtain ⟨ρ,rp,fit⟩ := compact.exists_cthickening_subset_open op inside
  refine ⟨ρ,rp,?_⟩
  filter_upwards [mesh] with n m
  refine ⟨fun c hc y hy=>m.1 (fit (mem_cthickening_of_dist_le y c ρ _ hc (mem_closedBall.mp hy))),m.2.1,?_⟩
  intro f x hx y hy
  by_contra! close
  have near : dist y x≤ρ := by rw [dist_eq_norm]; exact close.le
  exact disjoint_left.mp (m.2.2 f) (fit (mem_cthickening_of_dist_le y x ρ _ hx near)) hy

#print axioms interior_conforming_tail_of_open_patch
end
end SAQG.Sections.Gravity.ReggeInterpolation
