import Gravity.Section08ActualOrientedLocalMesh
import Gravity.Section08RegisteredWedgeOrientation

/-! The two charted rays bounding each actual tested wedge lie in the
same reconstructed cell, with their literal omitted-vertex labels.
The nonzero source oriented determinant suffices; the target cannot
cross zero because same-simplex distinct tetrahedra stay genuinely
distinct. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes SAQG.Sections.Gravity
open scoped Topology
noncomputable section
set_option maxHeartbeats 5250000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}
variable {K : Q n→Prop} {Ψ : Coord→Coord}

def originalRetainedFaceSideCell (R : PhysicalFiniteRefinement Q T E H) (n : ℕ) (K : Q n→Prop)
    (t : (R.face n).RetainedPair K) (b : Bool) : {q : Q n // K q} :=
  ⟨((R.face n).occurrence (.inl (t.1,b))).1,by cases b; exact t.2.2; exact t.2.1⟩

def originalRetainedFaceSidePerm (R : PhysicalFiniteRefinement Q T E H) (n : ℕ) (K : Q n→Prop)
    (t : (R.face n).RetainedPair K) (b : Bool) : Equiv.Perm FacetLabel :=
  if b then ((R.face n).interior t.1).future_perm else ((R.face n).interior t.1).past_perm

theorem ActualOrientedLocalMesh.actual_retained_face_matching_vertices
    (P : ActualOrientedLocalMesh R n K Ψ)
    (t : (R.face n).RetainedPair K) (b : Bool) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (i : FacetLabel) :
    (((P.cellPath (originalRetainedFaceSideCell R n K t b) s).S).boundaryProperParam
      ((R.face n).occurrence (.inl (t.1,b))).2).vertex i=
      (P.facePath s t).facet.toProperParam.vertex (originalRetainedFaceSidePerm R n K t b i) := by
  have V := P.path.vertices s t (originalRetainedFaceSidePerm R n K t b i)
  unfold originalLocalChartTimeMap at V
  rw [ite_eq_left hs] at V
  rw [V,AffineCell.actual_boundary_vertex_rechart _ _ _ (P.same_vertices s hs (originalRetainedFaceSideCell R n K t b))]
  apply congrArg (actualAffineChartPath Ψ s)
  cases b
  · exact ((R.face n).interior t.1).past_vertices i
  · exact ((R.face n).interior t.1).future_vertices i

theorem ActualOrientedLocalMesh.original_oriented_wedge_on_original_branch
    (P : ActualOrientedLocalMesh R n K Ψ)
    (h : H n) (r : OriginalFullStarRetained R n K h) (i : Fin (((R.registry n).walk h).length))
    (start : SignedGramAngle.orientedArea ((R.registry n).indexedIncidence h i).ray
      ((R.registry n).indexedIncidence h (finRotate _ i)).ray≠0)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    let old := SignedGramAngle.orientedArea ((R.registry n).indexedIncidence h i).ray
      ((R.registry n).indexedIncidence h (finRotate _ i)).ray
    let new := SignedGramAngle.orientedArea (P.path.incidence h r i s).ray
      (P.path.incidence h r (finRotate _ i) s).ray
    (0<new↔0<old) ∧ (new<0↔old<0) := by
  let D := R.registry n
  let M := R.face n
  let j := finRotate _ i
  let Xa := D.indexedIncidence h i
  let Ya := D.indexedIncidence h j
  let keep := fun t : T n=>K (M.occurrence (.inl (t,true))).1 ∧ K (M.occurrence (.inl (t,false))).1
  let e := (actual_charted_closed_star_entry D keep h r i).1
  let f := (actual_charted_closed_star_entry D keep h r j).1
  let b : Bool := match Xa.side with | .left => true | .right => false
  let c : Bool := match Ya.side with | .left => false | .right => true
  let q := originalRetainedFaceSideCell R n K e b
  let q' := originalRetainedFaceSideCell R n K f c
  have ex : Xa.after=(R.cell n q.1).S := by
    have a : Xa.A=D.A e.1 := (D.indexedIncidence_facet_label h i).1
    unfold PlaneIncidence.after
    cases he : Xa.side
    · change Xa.A.past=(R.cell n (originalRetainedFaceSideCell R n K e b).1).S
      rw [a]
      have E : b=false := by simp only [b,he]
      rw [E]
      exact (M.interior e.1).past_cell.symm
    · change Xa.A.future=(R.cell n (originalRetainedFaceSideCell R n K e b).1).S
      rw [a]
      have E : b=true := by simp only [b,he]
      rw [E]
      exact (M.interior e.1).future_cell.symm
  have ey : Ya.before=(R.cell n q'.1).S := by
    have a : Ya.A=D.A f.1 := (D.indexedIncidence_facet_label h j).1
    unfold PlaneIncidence.before
    cases he : Ya.side
    · change Ya.A.future=(R.cell n (originalRetainedFaceSideCell R n K f c).1).S
      rw [a]
      have E : c=true := by simp only [c,he]
      rw [E]
      exact (M.interior f.1).future_cell.symm
    · change Ya.A.past=(R.cell n (originalRetainedFaceSideCell R n K f c).1).S
      rw [a]
      have E : c=false := by simp only [c,he]
      rw [E]
      exact (M.interior f.1).past_cell.symm
  have eq : q=q' := Subtype.ext (original_physical_cell_injective R n
    (ex.symm.trans ((D.indexedIncidence_matches h i).trans ey)))
  let α := (M.occurrence (.inl (e.1,b))).2
  let β := (M.occurrence (.inl (f.1,c))).2
  let σ := originalRetainedFaceSidePerm R n K e b
  let τ := originalRetainedFaceSidePerm R n K f c
  let X := P.path.incidence h r i
  let Y := P.path.incidence h r j
  have mX (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : FacetLabel) :
      (((P.cellPath q t).S).boundaryProperParam α).vertex i=(X t).A.facet.toProperParam.vertex (σ i) :=
    P.actual_retained_face_matching_vertices e b t ht i
  have mY (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : FacetLabel) :
      (((P.cellPath q t).S).boundaryProperParam β).vertex i=(Y t).A.facet.toProperParam.vertex (τ i) := by
    rw [eq]
    exact P.actual_retained_face_matching_vertices f c t ht i
  have x0 : (X 0).ray=Xa.ray := P.path.initial_ray h r i
  have y0 : (Y 0).ray=Ya.ray := P.path.initial_ray h r j
  have eq0 : SignedGramAngle.orientedArea (X 0).ray (Y 0).ray=SignedGramAngle.orientedArea Xa.ray Ya.ray :=
    by rw [x0,y0]
  have init : SignedGramAngle.orientedArea (X 0).ray (Y 0).ray≠0 := by
    rw [eq0]
    exact start
  obtain ⟨xT,xA⟩ := P.path.ray_continuity h r i
  obtain ⟨yT,yA⟩ := P.path.ray_continuity h r j
  have out := actual_registered_same_cell_wedge_sign_persists
    (fun t=>actual_charted_closed_star_plane D keep (P.facePath t) h r) X Y (P.cellPath q)
    α β σ τ mX mY xT xA yT yA init hs
  change (0<SignedGramAngle.orientedArea (X s).ray (Y s).ray↔
    0<SignedGramAngle.orientedArea Xa.ray Ya.ray) ∧
    (SignedGramAngle.orientedArea (X s).ray (Y s).ray<0↔SignedGramAngle.orientedArea Xa.ray Ya.ray<0)
  rw [←eq0]
  exact out

#print axioms ActualOrientedLocalMesh.actual_retained_face_matching_vertices
#print axioms ActualOrientedLocalMesh.original_oriented_wedge_on_original_branch
end
end SAQG.Sections.Gravity.ReggeInterpolation
