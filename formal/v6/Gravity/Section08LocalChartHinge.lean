import Gravity.Section08ActualRechartedHingeResponse
import Gravity.Section08LocalChartLengthArray

/-! One original physical hinge response is reconstructed in either
chart. The geometric transport datum contains only the registered
common incidence and oriented label data, no numerical angle, area
or edge-length equalities. A fixed-chart resampling error follows
for the actual amplitudes from the physical quartic size bounds. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes GeodesicRescaled
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

variable {Q T E H Q' T' E' H' : ℕ→Type}
variable {R : PhysicalFiniteRefinement Q T E H} {R' : PhysicalFiniteRefinement Q' T' E' H'}

structure LocalPhysicalChartedHingeRegistry (R : PhysicalFiniteRefinement Q T E H) (R' : PhysicalFiniteRefinement Q' T' E' H')
    (n : ℕ) (h : H n) (h' : H' n) (Ψ : Coord→Coord) where
  mapIndex : actualHingeCircuitIndex R n h ≃ actualHingeCircuitIndex R' n h'
  rotates : ∀ i,mapIndex (finRotate _ i)=finRotate _ (mapIndex i)
  head : mapIndex ((R.registry n).headIndex h)=(R'.registry n).headIndex h'
  J : actualHingeCircuitIndex R n h→(Coord ≃L[ℝ] Coord)
  B : ℝ
  posB : 0<B
  op : ∀ i,‖(J i : Coord→L[ℝ] Coord)‖≤B
  J_exact : ∀ i,(J i : Coord→L[ℝ] Coord)=((actualHingeIncidence R n h i).after).vertexJacobian Ψ
  transported : ∀ i,(actualHingeIncidence R' n h' (mapIndex i)).after=
    (actualHingeIncidence R n h i).after.transportCell Ψ (J i) B posB (op i)
  facetTag : ∀ i,(actualHingeIncidence R' n h' (mapIndex i)).i=(actualHingeIncidence R n h i).i
  side : ∀ i,(actualHingeIncidence R' n h' (mapIndex i)).side=(actualHingeIncidence R n h i).side
  faceLabel : ∀ i b, (actualHingeIncidence R' n h' (mapIndex i)).facetVertexLabel b=
    (actualHingeIncidence R n h i).facetVertexLabel b
  hingeLabel : ∀ i j,(actualHingeIncidence R' n h' (mapIndex i)).afterHingeVertex j=
    (actualHingeIncidence R n h i).afterHingeVertex j

theorem LocalPhysicalChartedHingeRegistry.local_anchor_vertex_maps
    {n : ℕ} {h : H n} {h' : H' n} {Ψ : Coord→Coord} (C : LocalPhysicalChartedHingeRegistry R R' n h h' Ψ)
    (j : Option (Fin 2)) :
    (actualHingePlane R' n h').triangle.vertex j=Ψ ((actualHingePlane R n h).triangle.vertex j) := by
  let i := (R.registry n).headIndex h
  let X := actualHingeIncidence R n h i
  let X' := actualHingeIncidence R' n h' (C.mapIndex i)
  have X0 : X.after.vertex (X.afterHingeVertex j)=(actualHingePlane R n h).triangle.vertex j :=
    X.afterHingeVertex_physical j
  have X1 : X'.after.vertex (X'.afterHingeVertex j)=(actualHingePlane R' n h').triangle.vertex j :=
    X'.afterHingeVertex_physical j
  rw [←X0,←X1]
  change (actualHingeIncidence R' n h' (C.mapIndex i)).after.vertex
    ((actualHingeIncidence R' n h' (C.mapIndex i)).afterHingeVertex j)=_
  rw [C.hingeLabel,C.transported]
  exact X.after.transportCell_vertex Ψ (C.J i) C.B C.posB (C.op i) X.after_size
    (C.J_exact i) (X.afterHingeVertex j)

theorem PhysicalGeodesicHistory.actual_local_recharted_hingeArea_and_defect
    (G : PhysicalGeodesicHistory R) (G' : PhysicalGeodesicHistory R')
    (n : ℕ) (h : H n) (h' : H' n) (t : ℝ) (Ψ : Coord→Coord) (Ω : Set Coord)
    (K : LocalPhysicalChartControl G G' Ψ Ω t)
    (reg : LocalPhysicalChartedHingeRegistry R R' n h h' Ψ)
    (vertex : ∀ i j,(R'.cell n (R'.incidentCell n h' (reg.mapIndex i))).S.vertex j=
      Ψ ((R.cell n (R.incidentCell n h i)).S.vertex j))
    (L B : ℝ) (hL : 0≤L) (hB : 0≤B)
    (speed : ∀ o i j,SamePhysicalChartEdgeSize (G.edge n (R.incidentCell n h o) i j)
      (G'.edge n (R'.incidentCell n h' (reg.mapIndex o)) i j) Ψ Ω t L B)
    (orient : ∀ i,G'.pos n h' (reg.mapIndex i)=G.pos n h i)
    (strict : ∀ i, (actualHingePlane R n h).edgeTangentDet (actualHingeIncidence R n h i).after
      (G.squaredEdges n (R.incidentCell n h i) t)≠0) :
    G'.hingeArea n h' t=G.hingeArea n h t ∧ G'.hingeDefect n h' t=G.hingeDefect n h t := by
  let I := actualHingeCircuitIndex R n h
  let I' := actualHingeCircuitIndex R' n h'
  let X := actualHingeIncidence R n h
  let X' := actualHingeIncidence R' n h'
  let P := actualHingePlane R n h
  let P' := actualHingePlane R' n h'
  let f (i : I) := G.squaredEdges n (R.incidentCell n h i) t
  let f' (i : I') := G'.squaredEdges n (R'.incidentCell n h' i) t
  have E (i : I) : f' (reg.mapIndex i)=f i := by
    change G'.squaredEdges n (R'.incidentCell n h' (reg.mapIndex i)) t=G.squaredEdges n (R.incidentCell n h i) t
    exact G.actual_local_recharted_registered_squaredEdges G' n _ _ t Ψ Ω K (vertex i) L B hL hB (speed i)
  refine ⟨?_,?_⟩
  · unfold PhysicalGeodesicHistory.hingeArea
    apply congrArg RegisteredHingeArea.triangleArea
    let i := (R.registry n).headIndex h
    let i' := (R'.registry n).headIndex h'
    have ex (a b : Option (Fin 2)) :
        f' i' ((X' i').afterHingeVertex a) ((X' i').afterHingeVertex b)=
        f i ((X i).afterHingeVertex a) ((X i).afterHingeVertex b) := by
      rw [show i'=reg.mapIndex i from reg.head.symm,E i]
      change f i ((actualHingeIncidence R' n h' (reg.mapIndex i)).afterHingeVertex a)
        ((actualHingeIncidence R' n h' (reg.mapIndex i)).afterHingeVertex b)=_
      rw [reg.hingeLabel,reg.hingeLabel]
    change ![f' i' ((X' i').afterHingeVertex none) ((X' i').afterHingeVertex (some 0)),
      f' i' ((X' i').afterHingeVertex none) ((X' i').afterHingeVertex (some 1)),
      f' i' ((X' i').afterHingeVertex (some 0)) ((X' i').afterHingeVertex (some 1))]=_
    rw [ex,ex,ex]
    rfl
  · unfold PhysicalGeodesicHistory.hingeDefect
    change (∑ i : I',P'.actualEdgeWedge (X' i).after (f' i) (G'.pos n h' i) (X' i).ray (X' (finRotate _ i)).ray)=
      ∑ i : I,P.actualEdgeWedge (X i).after (f i) (G.pos n h i) (X i).ray (X (finRotate _ i)).ray
    rw [←Equiv.sum_comp reg.mapIndex]
    apply Finset.sum_congr rfl
    intro i _
    rw [←reg.rotates i,E i,orient i]
    exact actual_recharted_registered_wedge (X i) (X (finRotate _ i)) (X' (reg.mapIndex i))
      (X' (reg.mapIndex (finRotate _ i))) Ψ (reg.J i) reg.B reg.posB (reg.op i) (reg.J_exact i)
      ((R.registry n).indexedIncidence_matches h i)
      (by rw [reg.rotates i]; exact (R'.registry n).indexedIncidence_matches h' _)
      (reg.transported i) ⟨reg.facetTag i,reg.facetTag (finRotate _ i)⟩
      ⟨reg.side i,reg.side (finRotate _ i)⟩ (reg.faceLabel i true) (reg.faceLabel (finRotate _ i) false)
      (reg.hingeLabel i) (f i) (G.actual_squaredEdges_symmetric n _ t) (strict i) (G.pos n h i)

theorem LocalPhysicalChartedHingeRegistry.actual_local_registered_scale
    {n : ℕ} {h : H n} {h' : H' n} {Ψ : Coord→Coord} (C : LocalPhysicalChartedHingeRegistry R R' n h h' Ψ) :
    (R'.registry n).localHingeScale h'=C.B*(R.registry n).localHingeScale h := by
  let D := R.registry n
  let D' := R'.registry n
  have H (i : actualHingeCircuitIndex R n h) :
      (D'.indexedIncidence h' (C.mapIndex i)).after.h=C.B*(D.indexedIncidence h i).after.h := by
    exact congrArg AffineCell.h (C.transported i)
  have i' : C.mapIndex (C.mapIndex.symm (D'.maxIncidentIndex h'))=D'.maxIncidentIndex h' :=
    C.mapIndex.apply_symm_apply _
  apply le_antisymm
  · change (D'.indexedIncidence h' (D'.maxIncidentIndex h')).after.h≤_
    rw [←i',H]
    exact mul_le_mul_of_nonneg_left (D.indexedAfter_size_le_hingeScale h _) C.posB.le
  · have X := D'.indexedAfter_size_le_hingeScale h' (C.mapIndex (D.maxIncidentIndex h))
    rw [H] at X
    exact X

#print axioms LocalPhysicalChartedHingeRegistry.actual_local_registered_scale
#print axioms LocalPhysicalChartedHingeRegistry.local_anchor_vertex_maps
#print axioms PhysicalGeodesicHistory.actual_local_recharted_hingeArea_and_defect
end
end SAQG.Sections.Gravity.ReggeInterpolation
