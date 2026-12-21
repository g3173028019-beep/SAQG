import Gravity.Section08ActualRegisteredWedge
import Gravity.Section08PhysicalReverseLengths
import Gravity.Section08ChartedLengthArray
import Gravity.ReggeAdaptiveChartSampling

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

variable {Q T E H : ℕ→Type} {R R' : PhysicalFiniteRefinement Q T E H}

abbrev actualHingeCircuitIndex (R : PhysicalFiniteRefinement Q T E H) (n : ℕ) (h : H n) :=
  Fin ((R.registry n).walk h).length

abbrev actualHingePlane (R : PhysicalFiniteRefinement Q T E H) (n : ℕ) (h : H n) :=
  physicalAnchor (R.registry n).A ((R.registry n).ref h)

abbrev actualHingeIncidence (R : PhysicalFiniteRefinement Q T E H) (n : ℕ) (h : H n) :=
  (R.registry n).indexedIncidence h

structure PhysicalChartedHingeRegistry (R R' : PhysicalFiniteRefinement Q T E H)
    (n : ℕ) (h : H n) (Ψ : Coord→Coord) where
  mapIndex : actualHingeCircuitIndex R n h ≃ actualHingeCircuitIndex R' n h
  rotates : ∀ i,mapIndex (finRotate _ i)=finRotate _ (mapIndex i)
  head : mapIndex ((R.registry n).headIndex h)=(R'.registry n).headIndex h
  sameCell : ∀ i,R'.incidentCell n h (mapIndex i)=R.incidentCell n h i
  J : actualHingeCircuitIndex R n h→(Coord ≃L[ℝ] Coord)
  B : ℝ
  posB : 0<B
  op : ∀ i,‖(J i : Coord→L[ℝ] Coord)‖≤B
  J_exact : ∀ i,(J i : Coord→L[ℝ] Coord)=((actualHingeIncidence R n h i).after).vertexJacobian Ψ
  transported : ∀ i,(actualHingeIncidence R' n h (mapIndex i)).after=
    (actualHingeIncidence R n h i).after.transportCell Ψ (J i) B posB (op i)
  facetTag : ∀ i,(actualHingeIncidence R' n h (mapIndex i)).i=(actualHingeIncidence R n h i).i
  side : ∀ i,(actualHingeIncidence R' n h (mapIndex i)).side=(actualHingeIncidence R n h i).side
  faceLabel : ∀ i b, (actualHingeIncidence R' n h (mapIndex i)).facetVertexLabel b=
    (actualHingeIncidence R n h i).facetVertexLabel b
  hingeLabel : ∀ i j,(actualHingeIncidence R' n h (mapIndex i)).afterHingeVertex j=
    (actualHingeIncidence R n h i).afterHingeVertex j

theorem PhysicalChartedHingeRegistry.anchor_vertex_maps
    {n : ℕ} {h : H n} {Ψ : Coord→Coord} (C : PhysicalChartedHingeRegistry R R' n h Ψ)
    (j : Option (Fin 2)) :
    (actualHingePlane R' n h).triangle.vertex j=Ψ ((actualHingePlane R n h).triangle.vertex j) := by
  let i := (R.registry n).headIndex h
  let X := actualHingeIncidence R n h i
  let X' := actualHingeIncidence R' n h (C.mapIndex i)
  have X0 : X.after.vertex (X.afterHingeVertex j)=(actualHingePlane R n h).triangle.vertex j :=
    X.afterHingeVertex_physical j
  have X1 : X'.after.vertex (X'.afterHingeVertex j)=(actualHingePlane R' n h).triangle.vertex j :=
    X'.afterHingeVertex_physical j
  rw [←X0,←X1]
  change (actualHingeIncidence R' n h (C.mapIndex i)).after.vertex
    ((actualHingeIncidence R' n h (C.mapIndex i)).afterHingeVertex j)=_
  rw [C.hingeLabel,C.transported]
  exact X.after.transportCell_vertex Ψ (C.J i) C.B C.posB (C.op i) X.after_size
    (C.J_exact i) (X.afterHingeVertex j)

theorem PhysicalGeodesicHistory.actual_recharted_hingeArea_and_defect
    (G : PhysicalGeodesicHistory R) (G' : PhysicalGeodesicHistory R')
    (n : ℕ) (h : H n) (t : ℝ) (Ψ : Coord→Coord) (Ω : Set Coord)
    (K : SamePhysicalChartControl G G' Ψ Ω t)
    (reg : PhysicalChartedHingeRegistry R R' n h Ψ)
    (vertex : ∀ q i,(R'.cell n q).S.vertex i=Ψ ((R.cell n q).S.vertex i))
    (L B : ℝ) (hL : 0≤L) (hB : 0≤B)
    (speed : ∀ q i j,SamePhysicalChartEdgeSize (G.edge n q i j) (G'.edge n q i j) Ψ Ω t L B)
    (orient : ∀ i,G'.pos n h (reg.mapIndex i)=G.pos n h i)
    (strict : ∀ i, (actualHingePlane R n h).edgeTangentDet (actualHingeIncidence R n h i).after
      (G.squaredEdges n (R.incidentCell n h i) t)≠0) :
    G'.hingeArea n h t=G.hingeArea n h t ∧ G'.hingeDefect n h t=G.hingeDefect n h t := by
  let I := actualHingeCircuitIndex R n h
  let I' := actualHingeCircuitIndex R' n h
  let X := actualHingeIncidence R n h
  let X' := actualHingeIncidence R' n h
  let P := actualHingePlane R n h
  let P' := actualHingePlane R' n h
  let f (i : I) := G.squaredEdges n (R.incidentCell n h i) t
  let f' (i : I') := G'.squaredEdges n (R'.incidentCell n h i) t
  have E (i : I) : f' (reg.mapIndex i)=f i := by
    change G'.squaredEdges n (R'.incidentCell n h (reg.mapIndex i)) t=G.squaredEdges n (R.incidentCell n h i) t
    rw [reg.sameCell i]
    exact G.actual_recharted_registered_squaredEdges G' n _ t Ψ Ω K (vertex _) L B hL hB (speed _)
  refine ⟨?_,?_⟩
  · unfold PhysicalGeodesicHistory.hingeArea
    apply congrArg RegisteredHingeArea.triangleArea
    let i := (R.registry n).headIndex h
    let i' := (R'.registry n).headIndex h
    have ex (a b : Option (Fin 2)) :
        f' i' ((X' i').afterHingeVertex a) ((X' i').afterHingeVertex b)=
        f i ((X i).afterHingeVertex a) ((X i).afterHingeVertex b) := by
      rw [show i'=reg.mapIndex i from reg.head.symm,E i]
      change f i ((actualHingeIncidence R' n h (reg.mapIndex i)).afterHingeVertex a)
        ((actualHingeIncidence R' n h (reg.mapIndex i)).afterHingeVertex b)=_
      rw [reg.hingeLabel,reg.hingeLabel]
    change ![f' i' ((X' i').afterHingeVertex none) ((X' i').afterHingeVertex (some 0)),
      f' i' ((X' i').afterHingeVertex none) ((X' i').afterHingeVertex (some 1)),
      f' i' ((X' i').afterHingeVertex (some 0)) ((X' i').afterHingeVertex (some 1))]=_
    rw [ex,ex,ex]
    rfl
  · unfold PhysicalGeodesicHistory.hingeDefect
    change (∑ i : I',P'.actualEdgeWedge (X' i).after (f' i) (G'.pos n h i) (X' i).ray (X' (finRotate _ i)).ray)=
      ∑ i : I,P.actualEdgeWedge (X i).after (f i) (G.pos n h i) (X i).ray (X (finRotate _ i)).ray
    rw [←Equiv.sum_comp reg.mapIndex]
    apply Finset.sum_congr rfl
    intro i _
    rw [←reg.rotates i,E i,orient i]
    exact actual_recharted_registered_wedge (X i) (X (finRotate _ i)) (X' (reg.mapIndex i))
      (X' (reg.mapIndex (finRotate _ i))) Ψ (reg.J i) reg.B reg.posB (reg.op i) (reg.J_exact i)
      ((R.registry n).indexedIncidence_matches h i)
      (by rw [reg.rotates i]; exact (R'.registry n).indexedIncidence_matches h _)
      (reg.transported i) ⟨reg.facetTag i,reg.facetTag (finRotate _ i)⟩
      ⟨reg.side i,reg.side (finRotate _ i)⟩ (reg.faceLabel i true) (reg.faceLabel (finRotate _ i) false)
      (reg.hingeLabel i) (f i) (G.actual_squaredEdges_symmetric n _ t) (strict i) (G.pos n h i)

/-- In the actual nonlinear action, moving the test from the true
coordinate image to the affine barycenter is O(mesh scale) after
physical adaptive quartic packing. No curvature convergence is an
input, and both sides use the very same physical hinge response. -/
theorem PhysicalGeodesicHistory.actual_recharted_sampledAction_test_error
    [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)]
    (G : PhysicalGeodesicHistory R) (G' : PhysicalGeodesicHistory R')
    (n : ℕ) (t : ℝ) (Ψ : Coord→Coord) (Ω : Set Coord)
    (K : SamePhysicalChartControl G G' Ψ Ω t)
    (reg : ∀ h,PhysicalChartedHingeRegistry R R' n h Ψ)
    (vertex : ∀ q i,(R'.cell n q).S.vertex i=Ψ ((R.cell n q).S.vertex i))
    (L B : ℝ) (hL : 0≤L) (hB : 0≤B)
    (speed : ∀ q i j,SamePhysicalChartEdgeSize (G.edge n q i j) (G'.edge n q i j) Ψ Ω t L B)
    (orient : ∀ h i,G'.pos n h ((reg h).mapIndex i)=G.pos n h i)
    (strict : ∀ h i, (actualHingePlane R n h).edgeTangentDet (actualHingeIncidence R n h i).after
      (G.squaredEdges n (R.incidentCell n h i) t)≠0)
    (z : ∀ n,H n→Ref 2) (hz : ∀ h,z n h∈solid 2) (φ : Coord→ℝ)
    (a C A D U V : ℝ) (ha : 0≤a) (hC : 0≤C) (hA : 0≤A) (hD : 0≤D) (hU : 0≤U) (hV : 0≤V)
    (size : ∀ q,(R.cell n q).S.h≤a)
    (shape : ∀ q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (hΨ : ∀ h i, let P := (actualHingePlane R n h).triangle
      ‖Ψ (P.vertex i)-Ψ (P.embed (z n h))‖≤A*‖P.vertex i-P.embed (z n h)‖)
    (hφ : ∀ x y,|φ x-φ y|≤D*‖x-y‖)
    (areaBound : ∀ h,|G.hingeArea n h t|≤U*((R.registry n).localHingeScale h)^2)
    (defectBound : ∀ h,|G.hingeDefect n h t|≤V*((R.registry n).localHingeScale h)^2) :
    |G'.sampledAction φ z n t-G.sampledAction (φ ∘ Ψ) z n t|≤
      (2*D*A*(2*U*V))*(a*(physicalAdaptiveCountConstant C*(volume : Measure Coord).real (R.domain n))) := by
  let amp := fun h=>2*G.hingeArea n h t*G.hingeDefect n h t
  have HA (h : H n) : |amp h|≤(2*U*V)*((R.registry n).localHingeScale h)^4 := by
    simp only [amp,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    have E := mul_le_mul (areaBound h) (defectBound h) (abs_nonneg _) (by positivity)
    have W := mul_le_mul_of_nonneg_left E (by norm_num : 0≤(2:ℝ))
    nlinarith only [W]
  have Eq (h : H n) :=
    G.actual_recharted_hingeArea_and_defect G' n h t Ψ Ω K (reg h) vertex L B hL hB speed (orient h) (strict h)
  have T := physical_adaptive_chart_sample_replacement (R.registry n) (R.face n)
    (R.interiors_disjoint n) a C A D (2*U*V) ha hC hA hD (by positivity) size shape (z n) hz
    (fun h=>(actualHingePlane R' n h).triangle) Ψ (fun h=> (reg h).anchor_vertex_maps)
    hΨ φ hφ amp HA
  have E1 : G'.sampledAction φ z n t=
      ∑ h : H n,φ ((actualHingePlane R' n h).triangle.embed (z n h))*amp h := by
    unfold PhysicalGeodesicHistory.sampledAction
    apply Finset.sum_congr rfl
    intro h _
    rw [(Eq h).1,(Eq h).2]
    change 2*φ ((actualHingePlane R' n h).triangle.embed (z n h))*G.hingeArea n h t*G.hingeDefect n h t=_
    unfold amp
    ring
  have E2 : G.sampledAction (φ ∘ Ψ) z n t=
      ∑ h : H n,φ (Ψ ((R.registry n).registeredSample (z n) h))*amp h := by
    unfold PhysicalGeodesicHistory.sampledAction
    apply Finset.sum_congr rfl
    intro h _
    change 2*φ (Ψ ((R.registry n).registeredSample (z n) h))*G.hingeArea n h t*G.hingeDefect n h t=_
    unfold amp
    ring
  rw [E1,E2]
  exact T

#print axioms PhysicalChartedHingeRegistry.anchor_vertex_maps
#print axioms PhysicalGeodesicHistory.actual_recharted_hingeArea_and_defect
#print axioms PhysicalGeodesicHistory.actual_recharted_sampledAction_test_error
end
end SAQG.Sections.Gravity.ReggeInterpolation
