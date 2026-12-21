import Gravity.Section08ActualOrientedLocalMesh
import Gravity.Section08ActualRetainedCrossing

/-! Chart-local weak flux of the *constructed* oriented retained mesh.
An active charted star coefficient is its actual computed recharted
crossing sum on the inherited cycle. Entire halo faces/triangles
may be excised under the physical support guard, not fake cycles. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology Function
noncomputable section
set_option maxHeartbeats 2550000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}
variable {K : Q n→Prop} {Ψ : Coord→Coord}

def ActualOrientedLocalMesh.chartedFaceIncidences (P : ActualOrientedLocalMesh R n K Ψ)
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    MeshFaceIncidences {q : Q n // K q} ((R.face n).RetainedPair K) ((R.face n).RetainedExposed K)
      (fun q=>P.cellPath q s) (P.facePath s) where
  occurrence := ((R.face n).restrictCells K).occurrence
  interior := P.pair s hs

def ActualOrientedLocalMesh.activeChartDefect
    (P : ActualOrientedLocalMesh R n K Ψ) (s : ℝ) (p : Coord→EdgeMetric Coord)
    (h : {h : H n // OriginalFullStarRetained R n K h}) : ℝ :=
  -(∑ i : Fin (((R.registry n).walk h.1).length),(P.path.incidence h.1 h.2 i s).transition p)

private theorem incidence_side_transport_eq {P Q : PhysicalNormalPlane} (e : P=Q) (X : PlaneIncidence P) :
    ((e ▸ X : PlaneIncidence Q)).side=X.side := by cases e; rfl

theorem ActualOrientedLocalMesh.local_crossing_is_actual_charted_defect
    [Fintype ((R.face n).RetainedPair K)] [DecidableEq (H n)]
    (P : ActualOrientedLocalMesh R n K Ψ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (p : Coord→EdgeMetric Coord)
    (h : {h : H n // OriginalFullStarRetained R n K h}) :
    activeLocalCrossing (P.facePath s) (originalRestrictedStarLabel R n K)
      (fun t i=>((R.registry n).incidence (t.1,i)).side) p h=P.activeChartDefect s p h := by
  classical
  let D := R.registry n
  let T' := (R.face n).RetainedPair K
  let keep := fun t : T n=>K ((R.face n).occurrence (.inl (t,true))).1 ∧
    K ((R.face n).occurrence (.inl (t,false))).1
  let e := actual_charted_closed_star_entry D keep h.1 h.2
  let I := Fin (D.walk h.1).length
  let w : T'×TriangleLabel→ℝ := fun a=>
    let F := P.facePath s a.1
    let b := (D.incidence (a.1.1,a.2)).side
    SAQG.Sections.Gravity.crossingGluing (1/2) b (F.incidenceJet p b a.2 F.future) (F.incidenceJet p b a.2 F.past)
  let f : T'×TriangleLabel→Prop := fun a=>originalRestrictedStarLabel R n K a.1 a.2=some h
  have crossing (i : I) : (P.path.incidence h.1 h.2 i s).transition p=w (e i) := by
    let X := P.path.incidence h.1 h.2 i s
    have side : X.side=(D.incidence (((e i).1.1),(e i).2)).side := by
      have S : X.side=(D.indexedIncidence h.1 i).side := P.path.side_preserved h.1 h.2 i hs
      refine S.trans ?_
      change (D.indexedIncidence h.1 i).side=(D.incidence (D.walk h.1)[i.val]).side
      unfold PhysicalDevelopedRegistry.indexedIncidence
      exact incidence_side_transport_eq _ _
    change X.transition p=_
    rw [X.transition_eq_registered,side]
    rfl
  unfold activeLocalCrossing ActualOrientedLocalMesh.activeChartDefect
  congr 1
  change (∑ t : T',∑ i : TriangleLabel,if f (t,i) then w (t,i) else 0)=
    ∑ i : I,(P.path.incidence h.1 h.2 i s).transition p
  rw [←Fintype.sum_prod_type (fun a : T'×TriangleLabel=>if f a then w a else 0),←Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _=>e i) ?_ ?_ ?_ ?_
  · intro i _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(originalRestrictedStarLabel_eq_some R n K (e i).1 (e i).2 h).mpr ?_⟩
    exact (D.covers h.1 _).mp (List.getElem_mem i.isLt)
  · intro i _ j _ he
    have et : (D.walk h.1)[i.val]=(D.walk h.1)[j.val] :=
      congrArg (fun a : T'×TriangleLabel=>(a.1.1,a.2)) he
    exact Fin.ext ((D.nodup h.1).getElem_inj_iff.mp et)
  · rintro ⟨t,j⟩ ht
    have eq := (originalRestrictedStarLabel_eq_some R n K t j h).mp (Finset.mem_filter.mp ht).2
    have H := (D.covers h.1 (t.1,j)).mpr eq
    obtain ⟨i,hi,E⟩ := List.mem_iff_getElem.mp H
    refine ⟨⟨i,hi⟩,Finset.mem_univ _,Prod.ext (Subtype.ext ?_) ?_⟩
    · exact congrArg Prod.fst E
    · exact congrArg (Prod.snd : T n×TriangleLabel→TriangleLabel) E
  · intro i _
    exact crossing i

/-- The actual recharted local cell and star weak identity. All face
and triangle matching needed by Green's formula comes from the
original vertex registration and the computed oriented chart path.
Only outside-support geometry (not a supplied zero flux) is needed
for a cut exterior tetrahedron or an omitted halo triangle. -/
theorem ActualOrientedLocalMesh.charted_partial_atlas_exact_weak_flux
    [Fintype {q : Q n // K q}] [Fintype ((R.face n).RetainedPair K)]
    [Fintype ((R.face n).RetainedExposed K)] [DecidableEq (H n)]
    [Fintype {h : H n // OriginalFullStarRetained R n K h}]
    (P : ActualOrientedLocalMesh R n K Ψ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (p : Coord→EdgeMetric Coord) (k : ComponentField) (φ : Coord→ℝ) (hφ : ContDiff ℝ 2 φ)
    (disj : Pairwise (Disjoint on fun q=>interior (P.cellPath q s).S.physicalSimplex))
    (hReg : ∀ q i j,(fun x=>k x i j)=ᵐ[volume.restrict (P.cellPath q s).S.physicalSimplex]
      (fun _=>interpolant (P.cellPath q s).S p (axis i) (axis j)))
    (halo : ∀ t i,originalRestrictedStarLabel R n K t i=none→Disjoint (tsupport φ)
      (((P.facePath s t).facet.triangleProperParam i).embed '' solid 2))
    (exterior : ∀ e : (R.face n).RetainedExposed K,Disjoint (tsupport φ)
      ((((P.cellPath ((P.chartedFaceIncidences s hs).occurrence (.inr e)).1 s).S).boundaryProperParam
        ((P.chartedFaceIncidences s hs).occurrence (.inr e)).2).embed '' solid 3)) :
    invariantVolumeFactor*weakFlatScalarOn (⋃ q,(P.cellPath q s).S.physicalSimplex)
      inverseBackground k φ=
      ∑ h : {h : H n // OriginalFullStarRetained R n K h},
        2*P.activeChartDefect s p h*(∫ x,φ x ∂(actual_charted_closed_star_plane (R.registry n)
          (fun t=>K ((R.face n).occurrence (.inl (t,true))).1 ∧ K ((R.face n).occurrence (.inl (t,false))).1)
          (P.facePath s) h.1 h.2).triangle.measure) := by
  classical
  let D := R.registry n
  let keep := fun t : T n=>K ((R.face n).occurrence (.inl (t,true))).1 ∧ K ((R.face n).occurrence (.inl (t,false))).1
  let T' := (R.face n).RetainedPair K
  let H' := {h : H n // OriginalFullStarRetained R n K h}
  let F := fun h : H'=>(actual_charted_closed_star_plane D keep (P.facePath s) h.1 h.2).triangle
  have matched (t : T') (i : TriangleLabel) (h : H')
      (X : originalRestrictedStarLabel R n K t i=some h) :
      ∃ σ : Equiv.Perm (Option (Fin 2)),∀ j,
        ((P.facePath s t).facet.triangleProperParam i).vertex j=(F h).vertex (σ j) := by
    obtain ⟨σ,old⟩ := original_restricted_star_exact_physical_vertices R n K t i h X
    refine ⟨σ,fun j=>?_⟩
    have f := actual_triangle_vertex_rechart_from_tetrahedron (D.A t.1).facet (P.facePath s t).facet
      (originalLocalChartTimeMap Ψ s) (P.path.vertices s t) i j
    have H₂ := actual_charted_closed_star_plane_vertex D keep (P.facePath s) (originalLocalChartTimeMap Ψ s)
      (P.path.vertices s) h.1 h.2 (σ j)
    exact f.trans ((congrArg (originalLocalChartTimeMap Ψ s) (old j)).trans H₂.symm)
  have green := original_support_local_mesh_weak_flux (P.facePath s) (fun q=>P.cellPath q s)
    (P.chartedFaceIncidences s hs) disj p k hReg (originalRestrictedStarLabel R n K)
    (fun t i=>(D.incidence (t.1,i)).side) F φ hφ matched halo exterior
  rw [green]
  apply Finset.sum_congr rfl
  intro h _
  exact congrArg (fun z : ℝ=>2*z*(∫ x,φ x ∂(F h).measure)) (P.local_crossing_is_actual_charted_defect s hs p h)

#print axioms ActualOrientedLocalMesh.chartedFaceIncidences
#print axioms ActualOrientedLocalMesh.local_crossing_is_actual_charted_defect
#print axioms ActualOrientedLocalMesh.charted_partial_atlas_exact_weak_flux
end
end SAQG.Sections.Gravity.ReggeInterpolation
