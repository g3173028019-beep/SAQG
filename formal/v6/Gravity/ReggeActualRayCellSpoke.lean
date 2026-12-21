import Gravity.ReggeNormalizedConormalCoefficient
import Gravity.ReggeMovedSharedHinge
import Gravity.ProperCellBoundaryFlux

/-! On either actual cell of a registered face, the marked physical ray
is the one true missing-spoke vertex relative to the common registered
hinge anchor, modulo its two true tangent spokes. The local cap relabeling
and the incidence's hinge vertex permutation are accounted for. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

theorem AdjacentSpacelikeFacet.lower_chart_endpoint_in_cell
    (A : AdjacentSpacelikeFacet) (i : TriangleLabel) (q : Option (Fin 3))
    (S : AffineCell) (hS : S=A.future ∨ S=A.past) :
    ∃ j, (A.lowerChart i).toProperParam.vertex q=S.vertex j := by
  let tag := match i with | none => (capSwap 0).symm q | some _ => q
  have h : (A.lowerChart i).toProperParam.vertex q=A.facet.embed (simplexRefVertex tag) := by
    cases i with
    | some k => rfl
    | none =>
      change (A.facet.relabel (capSwap 0)).embed (simplexRefVertex q)=_
      rw [A.facet.relabel_embed,rebase_reference_vertex]
  rcases hS with hs|hs
  · exact ⟨A.futureVertex tag,h.trans ((A.future_geometry tag).trans (congrArg (fun U : AffineCell =>
      U.vertex (A.futureVertex tag)) hs.symm))⟩
  · exact ⟨A.pastVertex tag,h.trans ((A.past_geometry tag).trans (congrArg (fun U : AffineCell =>
      U.vertex (A.pastVertex tag)) hs.symm))⟩

theorem PlaneIncidence.lower_chart_tangent_to_hinge {P : PhysicalNormalPlane}
    (X : PlaneIncidence P) (w : Ref 2) :
    ((X.A.lowerChart X.i).lowerProperParam (lowerLabel X.i)).tangent w=
      P.triangle.tangent (rebaseLinear X.perm.symm w) := by
  let Q := X.A.facet.triangleProperParam X.i
  have h := P.triangle.same_vertices_rebased Q X.perm X.vertices
  calc
    _=Q.tangent w := by rw [←X.A.triangle_is_lower X.i]
    _=(Q.rebaseParam X.perm).tangent (rebaseLinear X.perm.symm w) := by
      change Q.tangent w=Q.tangent (rebaseLinear X.perm (rebaseLinear X.perm.symm w))
      have hInv : rebaseLinear X.perm (rebaseLinear X.perm.symm w)=w := by
        simpa only [Equiv.symm_symm] using rebaseLinear_inverse X.perm.symm w
      rw [hInv]
    _=_ := by rw [h]

theorem PlaneIncidence.lower_chart_base_is_hinge_vertex {P : PhysicalNormalPlane}
    (X : PlaneIncidence P) :
    (X.A.lowerChart X.i).base=P.triangle.vertex (X.perm none) := by
  let F := X.A.lowerChart X.i
  let k := lowerLabel X.i
  have h : (F.lowerProperParam k).vertex none=F.base := by
    simp [ProperParam.vertex,ProperParam.embed,simplexRefVertex,SpacelikeAffineFacet.lowerProperParam]
  rw [←h,←X.A.triangle_is_lower X.i]
  exact X.vertices none

def PlaneIncidence.signedNormalizedRayCoefficient {P : PhysicalNormalPlane}
    (X : PlaneIncidence P) (a : ℝ) : ℝ :=
  let k := lowerLabel X.i
  let c := a*(X.A.lowerChart X.i).outwardLowerCoordinate k k
  match X.side with | .left => c | .right => -c

theorem PlaneIncidence.signedNormalizedRayCoefficient_sq {P : PhysicalNormalPlane}
    (X : PlaneIncidence P) (a : ℝ) (ha : a≠0) :
    (X.signedNormalizedRayCoefficient a)^2=
      (((X.A.lowerChart X.i).lowerGram (lowerLabel X.i)).det/a^4)/
      ((X.A.lowerChart X.i).gram.det/a^6) := by
  unfold PlaneIncidence.signedNormalizedRayCoefficient
  dsimp only
  split
  · exact (X.A.lowerChart X.i).normalizedOutwardCoefficient_sq (lowerLabel X.i) a ha
  · rw [neg_sq]
    exact (X.A.lowerChart X.i).normalizedOutwardCoefficient_sq (lowerLabel X.i) a ha

theorem PlaneIncidence.physical_normalizedRay_from_cell_spoke {P : PhysicalNormalPlane}
    (X : PlaneIncidence P) (S : AffineCell) (hS : S=X.A.future ∨ S=X.A.past)
    (a : ℝ) (ha : a≠0) :
    ∃ (j : Vtx) (b c : ℝ), P.physical X.ray =
      X.signedNormalizedRayCoefficient a • (a⁻¹ • (S.vertex j-P.triangle.vertex none))+
      b • (a⁻¹ • P.triangle.tangent (refAxis 0))+c • (a⁻¹ • P.triangle.tangent (refAxis 1)) := by
  let F := X.A.lowerChart X.i
  let k := lowerLabel X.i
  let α := a*F.outwardLowerCoordinate k k
  let ε : ℝ := match X.side with | .left => 1 | .right => -1
  obtain ⟨j,hj⟩ := X.A.lower_chart_endpoint_in_cell X.i (some k) S hS
  obtain ⟨w,hw⟩ := F.outwardLower_eq_normalized_spoke_mod_hinge k a ha
  have hgeom : F.tangent (refAxis k)=S.vertex j-F.base := by
    have h := F.toProperParam.vertex_spoke k
    change F.toProperParam.vertex (some k)-F.toProperParam.vertex none=F.tangent (refAxis k) at h
    rw [hj,show F.toProperParam.vertex none=F.base by
      simp [SpacelikeAffineFacet.toProperParam,ProperParam.vertex,ProperParam.embed,simplexRefVertex]] at h
    exact h.symm
  let q := simplexRefVertex (X.perm none)
  have hbase : F.base=P.triangle.vertex none+P.triangle.tangent q := by
    rw [X.lower_chart_base_is_hinge_vertex]
    simp [ProperParam.vertex,ProperParam.embed,simplexRefVertex,q]
  have hs : X.signedNormalizedRayCoefficient a=ε*α := by
    unfold PlaneIncidence.signedNormalizedRayCoefficient
    dsimp only [ε,α,F,k]
    cases X.side <;> simp
  have hsign : P.physical X.ray=ε • F.outwardLower k := by
    rw [X.axis_coordinates]
    unfold PlaneIncidence.axis
    dsimp only [ε,F,k]
    cases X.side <;> simp [adaptedTriangleAxis,PlaneIncidence.conormal,X.A.conormal_is_lower]
  let W := ε • (rebaseLinear X.perm.symm w - (α*a⁻¹) • q)
  have hdec : P.physical X.ray=
      X.signedNormalizedRayCoefficient a • (a⁻¹ • (S.vertex j-P.triangle.vertex none))+
      P.triangle.tangent W := by
    rw [hsign,hw,X.lower_chart_tangent_to_hinge,hgeom,hbase,hs]
    dsimp only [W]
    simp only [map_smul,map_sub,smul_add,smul_sub,smul_smul]
    module
  have hlin : P.triangle.tangent W=
      (a*W 0) • (a⁻¹ • P.triangle.tangent (refAxis 0))+
      (a*W 1) • (a⁻¹ • P.triangle.tangent (refAxis 1)) := by
    conv_lhs => rw [←refAxis_sum W,Fin.sum_univ_two,map_add,map_smul,map_smul]
    simp only [smul_smul]
    rw [show a*W 0*a⁻¹=W 0 by field_simp [ha],show a*W 1*a⁻¹=W 1 by field_simp [ha]]
  refine ⟨j,a*W 0,a*W 1,?_⟩
  rw [hdec,hlin]
  abel

#print axioms AdjacentSpacelikeFacet.lower_chart_endpoint_in_cell
#print axioms PlaneIncidence.lower_chart_tangent_to_hinge
#print axioms PlaneIncidence.lower_chart_base_is_hinge_vertex
#print axioms PlaneIncidence.signedNormalizedRayCoefficient_sq
#print axioms PlaneIncidence.physical_normalizedRay_from_cell_spoke
end
end SAQG.Sections.Gravity.ReggeInterpolation
