import Gravity.Section08ActualChartedHalo
import Gravity.Section08ActualRetainedHingeResponse

/-! Complete retained-exterior support test for actual recharted
cells. Artificial exterior faces come from a literal dropped
neighbor, so their entire tetrahedron is separated before and after
charting. The original physical boundary has its own prescribed
positive distance from the compact interior test. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2450000

variable {Q T E H : ℕ→Type} (R : PhysicalFiniteRefinement Q T E H) (n : ℕ)

theorem original_nonzero_sample_has_full_retained_star
    (c : Coord) (s r a : ℝ) (margin : s+2*a≤r)
    (shape : ∀ q,(R.cell n q).S.h≤a) (φ : Coord→ℝ) (inside : tsupport φ⊆ball c s)
    (z : ∀ n,H n→Ref 2) (h : H n) (hz : z n h∈solid 2)
    (sample : φ (R.hingeSample z n h)≠0) :
    OriginalFullStarRetained R n (originalCellInCollar R n c r) h := by
  by_contra notActive
  have disj := original_dropped_full_star_off_whole_test R n h c s r a margin shape φ inside notActive
  exact (Set.disjoint_left.mp disj) (subset_tsupport φ sample) ⟨z n h,hz,rfl⟩

def originalRetainedExteriorProperParam (c : Coord) (r : ℝ)
    (e : (R.face n).RetainedExposed (originalCellInCollar R n c r)) : ProperParam 3 :=
  ((R.cell n ((R.face n).occurrence e.1).1).S).boundaryProperParam ((R.face n).occurrence e.1).2

def actualRechartedRetainedExteriorProperParam (c : Coord) (r : ℝ) (Ψ : Coord→Coord)
    (P : ActualOrientedLocalMesh R n (originalCellInCollar R n c r) Ψ)
    (e : (R.face n).RetainedExposed (originalCellInCollar R n c r)) : ProperParam 3 :=
  let q : {q : Q n // originalCellInCollar R n c r q} := ⟨((R.face n).occurrence e.1).1,e.2.1⟩
  (P.cellPath q 1).S.boundaryProperParam ((R.face n).occurrence e.1).2

theorem original_retained_exterior_entire_physical_clearance
    (c : Coord) (s r a ε : ℝ) (eps : ε≤r-(s+2*a)) (shape : ∀ q,(R.cell n q).S.h≤a)
    (φ : Coord→ℝ) (inside : tsupport φ⊆ball c s)
    (physical : ∀ f : E n,∀ x∈tsupport φ,∀ y∈
      (((R.cell n ((R.face n).occurrence (.inr f)).1).S).boundaryProperParam ((R.face n).occurrence (.inr f)).2).embed '' solid 3,ε≤‖y-x‖)
    (e : (R.face n).RetainedExposed (originalCellInCollar R n c r)) :
    ∀ x∈tsupport φ,∀ v∈solid 3,ε≤‖(originalRetainedExteriorProperParam R n c r e).embed v-x‖ := by
  let M := R.face n
  let K := originalCellInCollar R n c r
  let o := e.1
  have keep : K (M.occurrence o).1 := e.2.1
  intro x hx v hv
  change ε≤‖(((R.cell n (M.occurrence o).1).S).boundaryProperParam (M.occurrence o).2).embed v-x‖
  cases E : o with
  | inr f => exact physical f x hx _ ⟨v,hv,rfl⟩
  | inl v₀ =>
    obtain ⟨f,b⟩ := v₀
    have I := M.interior f
    have no := e.2.2 f b E
    let F := fun b : Bool=>((R.cell n (M.occurrence (.inl (f,b))).1).S).boundaryProperParam (M.occurrence (.inl (f,b))).2
    have image : (F true).embed '' solid 3=(F false).embed '' solid 3 := by
      exact ((F true).original_same_physical_vertices_image _ I.future_perm I.future_vertices).trans
        ((F false).original_same_physical_vertices_image _ I.past_perm I.past_vertices).symm
    have help (b : Bool) (drop : ¬K (M.occurrence (.inl (f,b))).1) (y : Coord) (hy : y∈(F b).embed '' solid 3) :
        ε≤‖y-x‖ := by
      obtain ⟨v,hv,rfl⟩ := hy
      let q := (M.occurrence (.inl (f,b))).1
      let S := (R.cell n q).S
      have H : (F b).embed v∈S.physicalSimplex :=
        S.original_whole_boundary_param_subset_simplex (M.occurrence (.inl (f,b))).2 ⟨v,hv,rfl⟩
      rw [S.physicalSimplex_eq_registeredHull] at H
      exact eps.trans (actual_dropped_cell_gives_strict_source_clearance S a (shape q) c s r drop x _ (inside hx)
        (S.simplex_subset_ball H))
    cases b
    · have keep' : K (M.occurrence (.inl (f,false))).1 := E ▸ keep
      have drop : ¬K (M.occurrence (.inl (f,true))).1 := fun hh=>no ⟨hh,keep'⟩
      have hV : (F false).embed v∈(F true).embed '' solid 3 := image.symm ▸ (show _∈(F false).embed '' solid 3 from ⟨v,hv,rfl⟩)
      exact help true drop _ hV
    · have keep' : K (M.occurrence (.inl (f,true))).1 := E ▸ keep
      have drop : ¬K (M.occurrence (.inl (f,false))).1 := fun hh=>no ⟨keep',hh⟩
      have hV : (F true).embed v∈(F false).embed '' solid 3 := image ▸ (show _∈(F true).embed '' solid 3 from ⟨v,hv,rfl⟩)
      exact help false drop _ hV

theorem actual_normal_target_exposed_outside_support
    (c : Coord) (s r a ε A m : ℝ) (eps : ε≤r-(s+2*a)) (hA : 0≤A) (hm : 0≤m)
    (shape : ∀ q,(R.cell n q).S.h≤a) (φ w : Coord→ℝ)
    (inside : tsupport φ⊆ball c s)
    (physical : ∀ f : E n,∀ x∈tsupport φ,∀ y∈
      (((R.cell n ((R.face n).occurrence (.inr f)).1).S).boundaryProperParam ((R.face n).occurrence (.inr f)).2).embed '' solid 3,ε≤‖y-x‖)
    (Ψ : Coord→Coord) (transportedSupport : tsupport w⊆Ψ '' tsupport φ)
    (P : ActualOrientedLocalMesh R n (originalCellInCollar R n c r) Ψ)
    (e : (R.face n).RetainedExposed (originalCellInCollar R n c r))
    (bound : A*‖(originalRetainedExteriorProperParam R n c r e).tangent‖<m*ε)
    (coLip : ∀ x∈tsupport φ,∀ v∈solid 3,let F := originalRetainedExteriorProperParam R n c r e;
      m*‖F.embed v-x‖≤‖Ψ (F.embed v)-Ψ x‖)
    (lip : ∀ v∈solid 3,∀ i,let F := originalRetainedExteriorProperParam R n c r e;
      ‖Ψ (F.vertex i)-Ψ (F.embed v)‖≤A*‖F.vertex i-F.embed v‖) :
    Disjoint (tsupport w) ((actualRechartedRetainedExteriorProperParam R n c r Ψ P e).embed '' solid 3) := by
  let F := originalRetainedExteriorProperParam R n c r e
  let F' := actualRechartedRetainedExteriorProperParam R n c r Ψ P e
  let q : {q : Q n // originalCellInCollar R n c r q} := ⟨((R.face n).occurrence e.1).1,e.2.1⟩
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have V (i : Vtx) : (P.cellPath q 1).S.vertex i=Ψ ((R.cell n q.1).S.vertex i) := by
    simpa [actualAffineChartPath] using P.same_vertices 1 one q i
  have J (i : FacetLabel) : F'.vertex i=Ψ (F.vertex i) :=
    AffineCell.actual_boundary_vertex_rechart _ _ Ψ V _ i
  exact (actual_recharted_entire_face_disjoint_from_true_image_test F F' Ψ _ ε A m hA hm bound J
    (original_retained_exterior_entire_physical_clearance R n c s r a ε eps shape φ inside physical e) coLip lip).mono_left transportedSupport

#print axioms original_nonzero_sample_has_full_retained_star
#print axioms original_retained_exterior_entire_physical_clearance
#print axioms actual_normal_target_exposed_outside_support
end
end SAQG.Sections.Gravity.ReggeInterpolation
