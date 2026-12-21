import Gravity.ReggeConstantNormalFrame

/-! A physical common vertex displacement and one actual constant
ambient metric: ten moved squared edges recover the affine pullback
metric, and the intrinsic normal Schur block is the true projected
pairing against the moved triangle. No angle gauge identity is an input. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

def tangentPairDet (G : LinearMap.BilinForm ℝ Coord) (x y : Coord) : ℝ :=
  G x x*G y y-(G x y)^2

def projectedNormal (G : LinearMap.BilinForm ℝ Coord) (x y z : Coord) : Coord :=
  z-((G y y*G x z-G x y*G y z)/tangentPairDet G x y) • x -
    ((G x x*G y z-G x y*G x z)/tangentPairDet G x y) • y

private theorem common_projection_denominator (D Q A B C W : ℝ) (hD : D≠0) :
    Q-(A/D)*B-(C/D)*W=(Q*D-A*B-C*W)/D := by
  apply (eq_div_iff hD).2
  calc
    _=Q*D-((A/D)*D)*B-((C/D)*D)*W := by ring
    _=_ := by rw [div_mul_cancel₀ _ hD,div_mul_cancel₀ _ hD]

private theorem schur_projection_scalar_left (A B C U V : ℝ) (hn : A*C-B^2≠0) :
    U-((C*U-B*V)/(A*C-B^2))*A-((A*V-B*U)/(A*C-B^2))*B=0 := by
  let D := A*C-B^2
  change U-((C*U-B*V)/D)*A-((A*V-B*U)/D)*B=0
  have hD : D≠0 := hn
  calc
    _=(U*D-(C*U-B*V)*A-(A*V-B*U)*B)/D := common_projection_denominator _ _ _ _ _ _ hD
    _=0 := by
      rw [show U*D-(C*U-B*V)*A-(A*V-B*U)*B=0 by dsimp [D]; ring,zero_div]

private theorem schur_projection_scalar_right (A B C U V : ℝ) (hn : A*C-B^2≠0) :
    V-((C*U-B*V)/(A*C-B^2))*B-((A*V-B*U)/(A*C-B^2))*C=0 := by
  let D := A*C-B^2
  change V-((C*U-B*V)/D)*B-((A*V-B*U)/D)*C=0
  have hD : D≠0 := hn
  calc
    _=(V*D-(C*U-B*V)*B-(A*V-B*U)*C)/D := common_projection_denominator _ _ _ _ _ _ hD
    _=0 := by
      rw [show V*D-(C*U-B*V)*B-(A*V-B*U)*C=0 by dsimp [D]; ring,zero_div]

theorem projectedNormal_pair_left (G : LinearMap.BilinForm ℝ Coord) (x y z : Coord)
    (hn : tangentPairDet G x y≠0) : G x (projectedNormal G x y z)=0 := by
  unfold projectedNormal
  simp only [map_sub,map_smul,smul_eq_mul]
  exact schur_projection_scalar_left (G x x) (G x y) (G y y) (G x z) (G y z) hn

theorem projectedNormal_pair_right (G : LinearMap.BilinForm ℝ Coord)
    (hG : ∀ x y,G x y=G y x) (x y z : Coord)
    (hn : tangentPairDet G x y≠0) : G y (projectedNormal G x y z)=0 := by
  unfold projectedNormal
  simp only [map_sub,map_smul,smul_eq_mul]
  rw [hG y x]
  exact schur_projection_scalar_right (G x x) (G x y) (G y y) (G x z) (G y z) hn

theorem scalarSchur_eq_projectedPair (G : LinearMap.BilinForm ℝ Coord)
    (hG : ∀ x y,G x y=G y x) (x y u v : Coord) (hn : tangentPairDet G x y≠0) :
    scalarSchur (G x x) (G x y) (G y y) (G x u) (G y u) (G x v) (G y v) (G u v)=
      G (projectedNormal G x y u) (projectedNormal G x y v) := by
  let w := projectedNormal G x y v
  have h1 : G x w=0 := projectedNormal_pair_left G x y v hn
  have h2 : G y w=0 := projectedNormal_pair_right G hG x y v hn
  have hsym₁ : G u x=G x u := hG _ _
  have hsym₂ : G u y=G y u := hG _ _
  have hFirst : G (projectedNormal G x y u) w=G u w := by
    unfold projectedNormal
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,h1,h2,
      mul_zero,sub_zero]
  change _=G (projectedNormal G x y u) w
  rw [hFirst]
  unfold w projectedNormal
  simp only [map_sub,map_smul,smul_eq_mul,hsym₁,hsym₂]
  unfold scalarSchur tangentPairDet
  ring

def AffineCell.movedLinear (S : AffineCell) (ξ : Coord→Coord) (t : ℝ) : Coord→L[ℝ] Coord :=
  ContinuousLinearMap.id ℝ Coord+t • S.vertexJacobian ξ

def movedVertex (ξ : Coord→Coord) (t : ℝ) (v : Coord) : Coord := v+t • ξ v

theorem AffineCell.movedLinear_apply (S : AffineCell) (ξ : Coord→Coord) (t : ℝ) (x : Coord) :
    S.movedLinear ξ t x=x+t • S.vertexJacobian ξ x := rfl

theorem AffineCell.movedLinear_edge (S : AffineCell) (h : 0<S.h)
    (ξ : Coord→Coord) (t : ℝ) (j k : Vtx) :
    S.movedLinear ξ t (S.vertex k-S.vertex j)=movedVertex ξ t (S.vertex k)-movedVertex ξ t (S.vertex j) := by
  rw [S.movedLinear_apply,S.vertexJacobian_edge h]
  unfold movedVertex
  rw [smul_sub]
  abel

theorem PlaneIncidence.movedLinear_axis_match {P : PhysicalNormalPlane}
    (X : PlaneIncidence P) (ξ : Coord→Coord) (t : ℝ) :
    X.before.movedLinear ξ t (P.physical X.ray)=X.after.movedLinear ξ t (P.physical X.ray) := by
  rw [X.axis_coordinates,X.before.movedLinear_apply,X.after.movedLinear_apply,
    X.vertexJacobian_axis_match ξ]

def AffineCell.movedSquaredEdges (S : AffineCell) (G : LinearMap.BilinForm ℝ Coord)
    (ξ : Coord→Coord) (t : ℝ) (j k : Vtx) : ℝ :=
  let d := movedVertex ξ t (S.vertex k)-movedVertex ξ t (S.vertex j)
  G d d

theorem AffineCell.movedSquaredEdges_eq_pullback (S : AffineCell) (h : 0<S.h)
    (G : LinearMap.BilinForm ℝ Coord) (ξ : Coord→Coord) (t : ℝ) :
    S.movedSquaredEdges G ξ t =
      S.constantSquaredEdge (G.comp (S.movedLinear ξ t).toLinearMap (S.movedLinear ξ t).toLinearMap) := by
  funext j k
  unfold AffineCell.movedSquaredEdges AffineCell.constantSquaredEdge
  change _=G (S.movedLinear ξ t (S.vertex k-S.vertex j)) (S.movedLinear ξ t (S.vertex k-S.vertex j))
  rw [S.movedLinear_edge h]

theorem PhysicalNormalPlane.actualMovedSchur_eq_projectedPair (P : PhysicalNormalPlane)
    (S : AffineCell) (h : 0<S.h)
    (G : LinearMap.BilinForm ℝ Coord) (hG : ∀ x y,G x y=G y x) (ξ : Coord→Coord) (t : ℝ)
    (u v : NVec ℝ)
    (hn : let x := S.movedLinear ξ t (P.triangle.tangent (refAxis 0))
          let y := S.movedLinear ξ t (P.triangle.tangent (refAxis 1))
          tangentPairDet G x y≠0) :
    let x := S.movedLinear ξ t (P.triangle.tangent (refAxis 0))
    let y := S.movedLinear ξ t (P.triangle.tangent (refAxis 1))
    P.actualEdgeSchur S (S.movedSquaredEdges G ξ t) u v=
      G (projectedNormal G x y (S.movedLinear ξ t (P.physical u)))
        (projectedNormal G x y (S.movedLinear ξ t (P.physical v))) := by
  let J := (S.movedLinear ξ t).toLinearMap
  let Q := G.comp J J
  have hQ (x y : Coord) : Q x y=Q y x := hG _ _
  dsimp only
  rw [S.movedSquaredEdges_eq_pullback h]
  change P.actualEdgeSchur S (S.constantSquaredEdge Q) u v=_
  rw [P.actualConstantSchur S h Q hQ]
  exact scalarSchur_eq_projectedPair G hG _ _ _ _ hn

end
end SAQG.Sections.Gravity.ReggeInterpolation
