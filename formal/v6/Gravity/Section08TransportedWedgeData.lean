import Gravity.Section08RechartedMeshImage
import Gravity.Section08MovingFrozenFrame
import Gravity.ReggeAffineConormalQuotient
import Gravity.ReggeStrictLengthCircuit
import Gravity.ReggeActualRayCellSpoke
import Gravity.ReggeSignedWedgeGauge

/-! The nonlinear intrinsic Schur/rapidity wedge is the same after
transporting the actual squared edge lengths and registered conormal
rays. Tangential shifts and positive normal representatives are
proved irrelevant, rather than postulating equality of packet data. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1450000

private theorem directionCoeffs_add (S : AffineCell) (x y : Coord) (i : Fin 4) :
    S.directionCoeffs (x+y) i=S.directionCoeffs x i+S.directionCoeffs y i := by
  unfold AffineCell.directionCoeffs
  rw [map_add]
  exact add_div _ _ _

private theorem directionCoeffs_smul (S : AffineCell) (a : ℝ) (x : Coord) (i : Fin 4) :
    S.directionCoeffs (a • x) i=a*S.directionCoeffs x i := by
  unfold AffineCell.directionCoeffs
  rw [map_smul]
  change a*S.frame.symm x i/S.h=a*(S.frame.symm x i/S.h)
  ring

def actualRecoveredEdgeBilin (S : AffineCell) (l : Vtx→Vtx→ℝ) : LinearMap.BilinForm ℝ Coord :=
  LinearMap.mk₂ ℝ (metricFromSquaredEdges S l)
    (by intro u v w; unfold metricFromSquaredEdges; simp_rw [directionCoeffs_add,mul_add,add_mul,Finset.sum_add_distrib])
    (by intro a u v; unfold metricFromSquaredEdges; simp only [smul_eq_mul]; simp_rw [directionCoeffs_smul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring)
    (by intro u v w; unfold metricFromSquaredEdges; simp_rw [directionCoeffs_add,mul_add,Finset.sum_add_distrib])
    (by intro a u v; unfold metricFromSquaredEdges; simp only [smul_eq_mul]; simp_rw [directionCoeffs_smul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring)

theorem actualRecoveredEdgeBilin_symmetric (S : AffineCell) (l : Vtx→Vtx→ℝ)
    (hs : ∀ i j,l i j=l j i) (u v : Coord) :
    actualRecoveredEdgeBilin S l u v=actualRecoveredEdgeBilin S l v u := by
  change metricFromSquaredEdges S l u v=metricFromSquaredEdges S l v u
  unfold metricFromSquaredEdges
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  rw [hs (some j) (some i)]
  ring

theorem physical_transportCell_recovered_pair (S : AffineCell) (Ψ : Coord→Coord)
    (J : Coord≃L[ℝ] Coord) (B : ℝ) (hB : 0<B) (hNorm : ‖(J : Coord→L[ℝ] Coord)‖≤B)
    (hS : 0<S.h) (l : Vtx→Vtx→ℝ) (u v : Coord) :
    actualRecoveredEdgeBilin (S.transportCell Ψ J B hB hNorm) l (J u) (J v)=
      actualRecoveredEdgeBilin S l u v := by
  let T := S.transportCell Ψ J B hB hNorm
  have H (x : Coord) (i : Fin 4) : T.directionCoeffs (J x) i=S.directionCoeffs x i := by
    change (S.frame.symm (J.symm ((rescalingEquiv B hB).symm (J x))) i)/(B*S.h)=
      (S.frame.symm x i)/S.h
    rw [rescalingEquiv_symm_apply,map_smul,J.symm_apply_apply,map_smul]
    change (B*S.frame.symm x i)/(B*S.h)=(S.frame.symm x i)/S.h
    field_simp [hB.ne',hS.ne']
  change metricFromSquaredEdges T l (J u) (J v)=metricFromSquaredEdges S l u v
  unfold metricFromSquaredEdges
  simp only [H]

theorem actual_projected_normal_rechart
    (G G' : LinearMap.BilinForm ℝ Coord) (J : Coord→L[ℝ] Coord)
    (hG : ∀ u v,G' (J u) (J v)=G u v) (x y w : Coord) :
    projectedNormal G' (J x) (J y) (J w)=J (projectedNormal G x y w) := by
  unfold projectedNormal tangentPairDet
  simp only [hG,map_sub,map_smul]

theorem actualEdgeSchur_eq_recovered_projection
    (P : PhysicalNormalPlane) (S : AffineCell) (l : Vtx→Vtx→ℝ)
    (hS : ∀ i j,l i j=l j i)
    (hD : P.edgeTangentDet S l≠0) (u v : NVec ℝ) :
    let G := actualRecoveredEdgeBilin S l
    let x := P.triangle.tangent (refAxis 0)
    let y := P.triangle.tangent (refAxis 1)
    P.actualEdgeSchur S l u v=
      G (projectedNormal G x y (P.physical u)) (projectedNormal G x y (P.physical v)) :=
  scalarSchur_eq_projectedPair _ (actualRecoveredEdgeBilin_symmetric S l hS) _ _ _ _ hD

theorem transported_actual_wedge_from_conormals
    {P P' : PhysicalNormalPlane} (S : AffineCell) (Ψ : Coord→Coord)
    (J : Coord≃L[ℝ] Coord) (B : ℝ) (hB : 0<B) (hNorm : ‖(J : Coord→L[ℝ] Coord)‖≤B)
    (hS : 0<S.h) (l : Vtx→Vtx→ℝ) (symm : ∀ i j,l i j=l j i)
    (hD : P.edgeTangentDet S l≠0)
    (u v u' v' : NVec ℝ) (pos : Bool)
    (H₁ : P'.triangle.tangent (refAxis 0)=J (P.triangle.tangent (refAxis 0)))
    (H₂ : P'.triangle.tangent (refAxis 1)=J (P.triangle.tangent (refAxis 1)))
    (c e : ℝ) (hc : 0<c) (he : 0<e) (a b a' b' : ℝ)
    (HU : P'.physical u'=c • J (P.physical u)+
      a • P'.triangle.tangent (refAxis 0)+b • P'.triangle.tangent (refAxis 1))
    (HV : P'.physical v'=e • J (P.physical v)+
      a' • P'.triangle.tangent (refAxis 0)+b' • P'.triangle.tangent (refAxis 1)) :
    P'.actualEdgeWedge (S.transportCell Ψ J B hB hNorm) l pos u' v'=
      P.actualEdgeWedge S l pos u v := by
  let T := S.transportCell Ψ J B hB hNorm
  let G := actualRecoveredEdgeBilin S l
  let G' := actualRecoveredEdgeBilin T l
  let x := P.triangle.tangent (refAxis 0)
  let y := P.triangle.tangent (refAxis 1)
  let x' := P'.triangle.tangent (refAxis 0)
  let y' := P'.triangle.tangent (refAxis 1)
  have hG (z w : Coord) : G' (J z) (J w)=G z w :=
    physical_transportCell_recovered_pair S Ψ J B hB hNorm hS l _ _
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

theorem registered_transported_plane_ray_mod_hinge {P P' : PhysicalNormalPlane}
    (X : PlaneIncidence P) (Y : PlaneIncidence P') (J : Coord→L[ℝ] Coord)
    (labels : Y.i=X.i) (side : Y.side=X.side)
    (facet : ∀ v,(Y.A.lowerChart Y.i).tangent v=J ((X.A.lowerChart X.i).tangent v)) :
    ∃ c : ℝ,0<c ∧ ∃ a b : ℝ, P'.physical Y.ray=c • J (P.physical X.ray)+
      a • P'.triangle.tangent (refAxis 0)+b • P'.triangle.tangent (refAxis 1) := by
  let F := X.A.lowerChart X.i
  let F' := Y.A.lowerChart Y.i
  let k := lowerLabel X.i
  let k' := lowerLabel Y.i
  have lk : k'=k := congrArg lowerLabel labels
  obtain ⟨c,hc,w,HW⟩ := F.transported_outward_ray_mod_hinge F' J k facet
  have W : F'.outwardLower k'=c • J (F.outwardLower k)+(F'.lowerProperParam k').tangent w := by
    simpa only [lk] using HW
  let e : ℝ := match X.side with | .left => 1 | .right => -1
  have RX : P.physical X.ray=e • F.outwardLower k := by
    rw [X.axis_coordinates]
    unfold PlaneIncidence.axis
    dsimp only [e,F,k]
    cases X.side <;> simp [adaptedTriangleAxis,PlaneIncidence.conormal,X.A.conormal_is_lower]
  have RY : P'.physical Y.ray=e • F'.outwardLower k' := by
    rw [Y.axis_coordinates]
    unfold PlaneIncidence.axis
    dsimp only [e,F',k']
    rw [←side]
    cases Y.side <;> simp [adaptedTriangleAxis,PlaneIncidence.conormal,Y.A.conormal_is_lower]
  let z := e • rebaseLinear Y.perm.symm w
  have H : P'.physical Y.ray=c • J (P.physical X.ray)+P'.triangle.tangent z := by
    rw [RY,RX,W,show (F'.lowerProperParam k').tangent w=P'.triangle.tangent (rebaseLinear Y.perm.symm w) from
      Y.lower_chart_tangent_to_hinge w]
    simp only [z,map_smul,smul_add,smul_smul,mul_comm e c]
  have E : P'.triangle.tangent z=z 0 • P'.triangle.tangent (refAxis 0)+z 1 • P'.triangle.tangent (refAxis 1) := by
    conv_lhs => rw [←refAxis_sum z,Fin.sum_univ_two,map_add,map_smul,map_smul]
  refine ⟨c,hc,z 0,z 1,?_⟩
  rw [H,E]
  abel

#print axioms physical_transportCell_recovered_pair
#print axioms transported_actual_wedge_from_conormals
#print axioms registered_transported_plane_ray_mod_hinge
end
end SAQG.Sections.Gravity.ReggeInterpolation
