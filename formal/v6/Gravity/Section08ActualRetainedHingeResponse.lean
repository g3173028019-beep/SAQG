import Gravity.Section08ActualChartedIntrinsicWedge
import Gravity.Section08ChartedLengthArray

/-! Exact same physical area and signed defect on an active reconstructed
star. The edge-array input is the original short-geodesic energy array
of the physical history; it is not a free array from another body. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 3600000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}
variable {K : Q n→Prop} {Ψ : Coord→Coord}

/-- The exact original circuit indices are kept at the true active star. -/
protected def ActualOrientedLocalMesh.rechartedIncidence (P : ActualOrientedLocalMesh R n K Ψ)
    (h : H n) (r : OriginalFullStarRetained R n K h) (i : Fin (((R.registry n).walk h).length)) :=
  P.path.incidence h r i 1

protected def ActualOrientedLocalMesh.rechartedPlane (P : ActualOrientedLocalMesh R n K Ψ)
    (h : H n) (r : OriginalFullStarRetained R n K h) :=
  actual_charted_closed_star_plane (R.registry n)
    (fun t=>K ((R.face n).occurrence (.inl (t,true))).1 ∧ K ((R.face n).occurrence (.inl (t,false))).1)
    (P.facePath 1) h r

private theorem one_ab : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩

theorem ActualOrientedLocalMesh.recharted_triangle_vertices (P : ActualOrientedLocalMesh R n K Ψ)
    (h : H n) (r : OriginalFullStarRetained R n K h) (i : Option (Fin 2)) :
    (P.rechartedPlane h r).triangle.vertex i=Ψ ((actualHingePlane R n h).triangle.vertex i) := by
  have H := actual_charted_closed_star_plane_vertex (R.registry n)
    (fun t=>K ((R.face n).occurrence (.inl (t,true))).1 ∧ K ((R.face n).occurrence (.inl (t,false))).1)
    (P.facePath 1) (originalLocalChartTimeMap Ψ 1) (P.path.vertices 1) h r i
  simpa [ActualOrientedLocalMesh.rechartedPlane,actualHingePlane,originalLocalChartTimeMap,one_ab,actualAffineChartPath] using H

theorem ActualOrientedLocalMesh.recharted_incidence_facet_vertices (P : ActualOrientedLocalMesh R n K Ψ)
    (h : H n) (r : OriginalFullStarRetained R n K h) (i : Fin (((R.registry n).walk h).length)) (j : FacetLabel) :
    (P.rechartedIncidence h r i).A.facet.toProperParam.vertex j=Ψ (((R.registry n).indexedIncidence h i).A.facet.toProperParam.vertex j) := by
  let D := R.registry n
  let e := actual_charted_closed_star_entry D (fun t=>K ((R.face n).occurrence (.inl (t,true))).1 ∧
    K ((R.face n).occurrence (.inl (t,false))).1) h r i
  have v := P.path.vertices 1 e.1 j
  have l := (D.indexedIncidence_facet_label h i).1
  change (P.facePath 1 e.1).facet.toProperParam.vertex j=Ψ (((D.indexedIncidence h i).A).facet.toProperParam.vertex j)
  rw [v,l]
  simp [D,e,actual_charted_closed_star_entry,originalLocalChartTimeMap,actualAffineChartPath]

theorem ActualOrientedLocalMesh.recharted_incidence_after_vertices (P : ActualOrientedLocalMesh R n K Ψ)
    (h : H n) (r : OriginalFullStarRetained R n K h) (i : Fin (((R.registry n).walk h).length)) (j : Vtx) :
    (P.rechartedIncidence h r i).after.vertex j=Ψ (((R.registry n).indexedIncidence h i).after.vertex j) := by
  let D := R.registry n
  let M := R.face n
  let e := (actual_charted_closed_star_entry D (fun t=>K (M.occurrence (.inl (t,true))).1 ∧
    K (M.occurrence (.inl (t,false))).1) h r i).1
  let X := D.indexedIncidence h i
  let Y := P.rechartedIncidence h r i
  have l := (D.indexedIncidence_facet_label h i).1
  have a : X.A=D.A e.1 := l
  have b : Y.A=P.facePath 1 e := rfl
  have side : Y.side=X.side := P.path.side_preserved h r i one_ab
  change Y.after.vertex j=Ψ (X.after.vertex j)
  unfold PlaneIncidence.after
  rw [side]
  cases X.side
  · rw [a,b]
    have A := P.past 1 one_ab e
    rw [←(M.interior e.1).past_cell] at A
    let q := originalRetainedFaceSideCell R n K e false
    rw [show (R.cell n (M.occurrence (.inl (e.1,false))).1).S=(R.cell n q.1).S from rfl,
      originalLocalChartUnderlyingCell_of_registered R n K P.cellPath 1 q] at A
    rw [A]
    rw [←(M.interior e.1).past_cell]
    simpa [q,originalRetainedFaceSideCell,actualAffineChartPath] using P.same_vertices 1 one_ab q j
  · rw [a,b]
    have A := P.future 1 one_ab e
    rw [←(M.interior e.1).future_cell] at A
    let q := originalRetainedFaceSideCell R n K e true
    rw [show (R.cell n (M.occurrence (.inl (e.1,true))).1).S=(R.cell n q.1).S from rfl,
      originalLocalChartUnderlyingCell_of_registered R n K P.cellPath 1 q] at A
    rw [A]
    rw [←(M.interior e.1).future_cell]
    simpa [q,originalRetainedFaceSideCell,actualAffineChartPath] using P.same_vertices 1 one_ab q j

theorem ActualOrientedLocalMesh.original_actual_retained_hinge_response
    (P : ActualOrientedLocalMesh R n K Ψ) (G : PhysicalGeodesicHistory R)
    (h : H n) (r : OriginalFullStarRetained R n K h) (t : ℝ)
    (strict : ∀ i,(actualHingePlane R n h).edgeTangentDet ((R.registry n).indexedIncidence h i).after
      (G.squaredEdges n (R.incidentCell n h i) t)≠0) :
    let D := R.registry n
    let X := P.rechartedIncidence h r
    let f := fun i=>G.squaredEdges n (R.incidentCell n h i) t
    let e := fun j k=>f (D.headIndex h) ((X (D.headIndex h)).afterHingeVertex j) ((X (D.headIndex h)).afterHingeVertex k)
    (RegisteredHingeArea.triangleArea ![e none (some 0),e none (some 1),e (some 0) (some 1)]=G.hingeArea n h t) ∧
    (∑ i : Fin (D.walk h).length,(P.rechartedPlane h r).actualEdgeWedge (X i).after (f i)
      (G.pos n h i) (X i).ray (X (finRotate _ i)).ray)=G.hingeDefect n h t := by
  intro D X f e
  let X₀ := D.indexedIncidence h
  let P₀ := actualHingePlane R n h
  have htag (i : Fin (D.walk h).length) : (X i).i=(X₀ i).i :=
    (D.indexedIncidence_facet_label h i).2.symm
  have hside (i : Fin (D.walk h).length) : (X i).side=(X₀ i).side := P.path.side_preserved h r i one_ab
  constructor
  · have tag (j : Option (Fin 2)) :
        (X (D.headIndex h)).afterHingeVertex j=(X₀ (D.headIndex h)).afterHingeVertex j :=
      actual_chart_transport_hinge_labels (X₀ (D.headIndex h)) (X (D.headIndex h)) Ψ
        (P.recharted_incidence_after_vertices h r _) (P.recharted_triangle_vertices h r) j
    unfold PhysicalGeodesicHistory.hingeArea PhysicalGeodesicHistory.hingeSquaredSides
    dsimp only [e,f]
    simp only [tag]
    rfl
  · change (∑ i : Fin (D.walk h).length,(P.rechartedPlane h r).actualEdgeWedge (X i).after (f i)
        (G.pos n h i) (X i).ray (X (finRotate _ i)).ray)=
      ∑ i : Fin (D.walk h).length,P₀.actualEdgeWedge (X₀ i).after (f i) (G.pos n h i)
        (X₀ i).ray (X₀ (finRotate _ i)).ray
    apply Finset.sum_congr rfl
    intro i _
    exact actual_intrinsic_wedge_from_transported_vertices (X₀ i) (X₀ (finRotate _ i)) (X i) (X (finRotate _ i)) Ψ
      (D.indexedIncidence_matches h i) (ActualOrientedLocalMesh.original_active_star_closed R n P h r one_ab i)
      (P.recharted_incidence_after_vertices h r i) (P.recharted_incidence_facet_vertices h r i)
      (P.recharted_incidence_facet_vertices h r (finRotate _ i)) (P.recharted_triangle_vertices h r)
      (htag i) (htag _) (hside i) (hside _) (f i) (G.actual_squaredEdges_symmetric n _ t) (strict i) (G.pos n h i)

#print axioms ActualOrientedLocalMesh.recharted_triangle_vertices
#print axioms ActualOrientedLocalMesh.recharted_incidence_facet_vertices
#print axioms ActualOrientedLocalMesh.recharted_incidence_after_vertices
#print axioms ActualOrientedLocalMesh.original_actual_retained_hinge_response
end
end SAQG.Sections.Gravity.ReggeInterpolation
