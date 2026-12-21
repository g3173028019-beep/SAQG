import Gravity.Section08ActualRegisteredWedge

/-! Intrinsic wedge and area readbacks from the SAME ordered physical vertices;
no arbitrary agreement of radius conventions or supplied target Lorentz data. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1950000

theorem actual_same_vertices_recovered_pair (S T : AffineCell) (hS : 0<S.h) (hT : 0<T.h)
    (Ψ : Coord→Coord) (vertex : ∀ j,T.vertex j=Ψ (S.vertex j))
    (l : Vtx→Vtx→ℝ) (u v : Coord) :
    actualRecoveredEdgeBilin T l (S.vertexJacobian Ψ u) (S.vertexJacobian Ψ v)=
      actualRecoveredEdgeBilin S l u v := by
  let J := S.vertexJacobian Ψ
  have axisMap (i : Fin 4) : J (S.physicalLinear (refAxis i))=T.physicalLinear (refAxis i) := by
    rw [←S.physical_spoke,←T.physical_spoke]
    exact (S.vertexJacobian_spoke hS Ψ (some i)).trans (by rw [vertex,vertex])
  have H (x : Coord) (i : Fin 4) : T.directionCoeffs (J x) i=S.directionCoeffs x i := by
    conv_lhs => rw [←S.direction_expansion hS x]
    simp only [map_sum,map_smul,axisMap]
    unfold AffineCell.directionCoeffs
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_div]
    simp_rw [show ∀ j, (S.frame.symm x j/S.h*T.frame.symm (T.physicalLinear (refAxis j)) i)/T.h=
        S.directionCoeffs x j*refAxis j i from fun j=>by
      rw [mul_div_assoc]
      exact congrArg _ (T.coeffs_physical_axis hT j i)]
    simp [refAxis, mul_ite,AffineCell.directionCoeffs]
  change metricFromSquaredEdges T l (J u) (J v)=metricFromSquaredEdges S l u v
  unfold metricFromSquaredEdges
  simp only [H]

theorem actual_same_vertices_registered_facet_tangent
    {P P' : PhysicalNormalPlane} (X : PlaneIncidence P) (Y : PlaneIncidence P')
    (after : Bool) (Ψ : Coord→Coord) (hS : 0<(X.facetCell after).h)
    (vertex : ∀ j,(Y.facetCell after).vertex j=Ψ ((X.facetCell after).vertex j))
    (labels : Y.facetVertexLabel after=X.facetVertexLabel after) (label : Y.i=X.i) :
    ∀ v,(Y.A.lowerChart Y.i).tangent v=(X.facetCell after).vertexJacobian Ψ ((X.A.lowerChart X.i).tangent v) := by
  let S := X.facetCell after
  let T := Y.facetCell after
  let j := X.facetVertexLabel after
  let J := S.vertexJacobian Ψ
  have H (a b : Vtx) : T.vertex b-T.vertex a=J (S.vertex b-S.vertex a) := by
    rw [vertex,vertex]; exact (S.vertexJacobian_edge hS Ψ a b).symm
  have tangent (v : Ref 3) : Y.A.facet.tangent v=J (X.A.facet.tangent v) := by
    rw [Y.registered_facet_tangent_span after,X.registered_facet_tangent_span after,labels]
    change tangentialVector (T.vertex ∘ j) v=J (tangentialVector (S.vertex ∘ j) v)
    simp only [tangentialVector,Function.comp_apply,map_sum,map_smul,H]
  intro v
  rw [label]
  cases X.i with
  | none =>
    change Y.A.facet.tangent (rebaseLinear (capSwap 0) v)=J (X.A.facet.tangent (rebaseLinear (capSwap 0) v))
    exact tangent _
  | some k => exact tangent v

theorem actual_same_vertex_wedge_from_conormals
    {P P' : PhysicalNormalPlane} (S T : AffineCell) (J : Coord→L[ℝ] Coord)
    (l : Vtx→Vtx→ℝ) (symm : ∀ i j,l i j=l j i)
    (paired : ∀ u v, actualRecoveredEdgeBilin T l (J u) (J v)=actualRecoveredEdgeBilin S l u v)
    (hD : P.edgeTangentDet S l≠0)
    (u v u' v' : NVec ℝ) (pos : Bool)
    (H₁ : P'.triangle.tangent (refAxis 0)=J (P.triangle.tangent (refAxis 0)))
    (H₂ : P'.triangle.tangent (refAxis 1)=J (P.triangle.tangent (refAxis 1)))
    (c e : ℝ) (hc : 0<c) (he : 0<e) (a b a' b' : ℝ)
    (HU : P'.physical u'=c • J (P.physical u)+
      a • P'.triangle.tangent (refAxis 0)+b • P'.triangle.tangent (refAxis 1))
    (HV : P'.physical v'=e • J (P.physical v)+
      a' • P'.triangle.tangent (refAxis 0)+b' • P'.triangle.tangent (refAxis 1)) :
    P'.actualEdgeWedge T l pos u' v'=
      P.actualEdgeWedge S l pos u v := by
  let G := actualRecoveredEdgeBilin S l
  let G' := actualRecoveredEdgeBilin T l
  let x := P.triangle.tangent (refAxis 0)
  let y := P.triangle.tangent (refAxis 1)
  let x' := P'.triangle.tangent (refAxis 0)
  let y' := P'.triangle.tangent (refAxis 1)
  have hG (z w : Coord) : G' (J z) (J w)=G z w :=
    paired z w
  have hD' : P'.edgeTangentDet T l≠0 := by
    change tangentPairDet G' x' y'≠0
    change x'=J x at H₁
    change y'=J y at H₂
    simp only [H₁,H₂,tangentPairDet,hG]
    exact hD
  let pr := fun w=>projectedNormal G x y w
  let pr' := physicalHingeProjection G' x' y'
  have M (w : Coord) : pr' (J w)=J (pr w) := by
    rw [show pr' (J w)=projectedNormal G' x' y' (J w) from physicalHingeProjection_apply _ _ _ _]
    change x'=J x at H₁
    change y'=J y at H₂
    rw [H₁,H₂]
    exact actual_projected_normal_rechart G G' J hG x y w
  have hZ := projectedNormal_tangents G' (actualRecoveredEdgeBilin_symmetric T l symm)
    x' y' hD'
  have Z₁ : pr' x'=0 := (physicalHingeProjection_apply _ _ _ _).trans hZ.1
  have Z₂ : pr' y'=0 := (physicalHingeProjection_apply _ _ _ _).trans hZ.2
  have PU : pr' (P'.physical u')=c • J (pr (P.physical u)) := by
    change P'.physical u'=c • J (P.physical u)+a • x'+b • y' at HU
    rw [HU]
    simp only [map_add,map_smul,Z₁,Z₂,smul_zero,add_zero,M]
  have PV : pr' (P'.physical v')=e • J (pr (P.physical v)) := by
    change P'.physical v'=e • J (P.physical v)+a' • x'+b' • y' at HV
    rw [HV]
    simp only [map_add,map_smul,Z₁,Z₂,smul_zero,add_zero,M]
  have C (w z : NVec ℝ) : P'.actualEdgeSchur T l w z=G' (pr' (P'.physical w)) (pr' (P'.physical z)) := by
    rw [actualEdgeSchur_eq_recovered_projection P' T l symm hD' w z]
    simp only [pr',physicalHingeProjection_apply]
    rfl
  have D (w z : NVec ℝ) : P.actualEdgeSchur S l w z=G (pr (P.physical w)) (pr (P.physical z)) :=
    actualEdgeSchur_eq_recovered_projection P S l symm hD w z
  have SS (n m : ℝ) (w z : Coord) : G' (n • J w) (m • J z)=n*m*G w z := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hG]
    ring
  unfold PhysicalNormalPlane.actualEdgeWedge
  change SignedGramAngle.signedAngle pos (P'.actualEdgeSchur T l u' u')
    (P'.actualEdgeSchur T l v' v') (P'.actualEdgeSchur T l u' v')=_
  simp only [C,PU,PV,SS,D,←pow_two]
  have E := signedWedge_scaled_angle pos (G (pr (P.physical u)) (pr (P.physical u)))
    (G (pr (P.physical v)) (pr (P.physical v))) (G (pr (P.physical u)) (pr (P.physical v))) c e hc.ne' he.ne'
  simpa only [scaledWedgeOrientation,show 0<c*e from mul_pos hc he,ite_true] using E

#print axioms actual_same_vertices_recovered_pair
#print axioms actual_same_vertices_registered_facet_tangent
#print axioms actual_same_vertex_wedge_from_conormals
end
end SAQG.Sections.Gravity.ReggeInterpolation
