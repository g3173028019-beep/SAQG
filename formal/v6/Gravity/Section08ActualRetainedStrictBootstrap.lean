import Gravity.Section08ActualRetainedPhysicalRemainder
import Gravity.ReggePhysicalCircuitUniformTaylor

/-! No circular strict-angle hypothesis. Nearness of the true normalized
geodesic edge array to the genuine compact flat Gram gives a nonzero
tangent determinant in the target, which is *exactly* the same intrinsic
determinant in the original registered triangle. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Metric AffineStar SimplexStokes
open scoped Topology
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 680

theorem actual_same_vertices_edgeTangentDet
    {P Q : PhysicalNormalPlane} (X : PlaneIncidence P) (Y : PlaneIncidence Q)
    (Ξ : Coord→Coord) (cell : ∀ j,Y.after.vertex j=Ξ (X.after.vertex j))
    (tri : ∀ j,Q.triangle.vertex j=Ξ (P.triangle.vertex j))
    (l : EdgeData) : Q.edgeTangentDet Y.after l=P.edgeTangentDet X.after l := by
  let L := X.after.vertexJacobian Ξ
  have E (j : Fin 2) : Q.triangle.tangent (refAxis j)=L (P.triangle.tangent (refAxis j)) := by
    rw [←Q.triangle.vertex_spoke,←P.triangle.vertex_spoke]
    rw [←X.afterHingeVertex_physical,←X.afterHingeVertex_physical,
      show Q.triangle.vertex (some j)=Ξ (X.after.vertex (X.afterHingeVertex (some j))) by rw [tri,X.afterHingeVertex_physical],
      show Q.triangle.vertex none=Ξ (X.after.vertex (X.afterHingeVertex none)) by rw [tri,X.afterHingeVertex_physical]]
    exact (X.after.vertexJacobian_edge X.after_size Ξ _ _).symm
  have B (u v : Coord) : metricFromSquaredEdges Y.after l (L u) (L v)=metricFromSquaredEdges X.after l u v :=
    actual_same_vertices_recovered_pair X.after Y.after X.after_size Y.after_size Ξ cell l u v
  unfold PhysicalNormalPlane.edgeTangentDet
  dsimp only
  rw [E,E,B,B,B]

theorem actual_normalized_wedge_tangentDet_read
    {I : Type} [Fintype I] {P : PhysicalNormalPlane}
    (X : I→PlaneIncidence P) (next : Equiv.Perm I) (a : ℝ) (i : I) (z : I→EdgeData) :
    wedgeTangentDet (actualCircuitWedgeGramMap X next a i z)=
      (a⁻¹)^4*P.edgeTangentDet (X i).after (a^2 • z i) := by
  change wedgeTangentDet (normalizedPhysicalGram (X i).after a
    (normalizedWedgeFrame P a (X i).ray (X (next i)).ray) (z i))=_
  have H0 : normalizedWedgeFrame P a (X i).ray (X (next i)).ray 0=a⁻¹ • P.triangle.tangent (refAxis 0) := rfl
  have H1 : normalizedWedgeFrame P a (X i).ray (X (next i)).ray 1=a⁻¹ • P.triangle.tangent (refAxis 1) := rfl
  simp only [wedgeTangentDet,normalizedPhysicalGram_apply,H0,H1,metricFromSquaredEdges_smul_left,
    metricFromSquaredEdges_smul_right,PhysicalNormalPlane.edgeTangentDet]
  ring

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}
variable {K : Q n→Prop} {Ξ : Coord→Coord}

theorem actual_original_retained_tangent_strict_from_normalized_nearness (C μ A : ℝ) (hμ : 0<μ) (A0 : 0≤A) :
    ∃ δ>0,∀ (P : ActualOrientedLocalMesh R n K Ξ) (G : PhysicalGeodesicHistory R)
      (h : H n) (w : OriginalFullStarRetained R n K h) (t a : ℝ),0<a→
      let X := P.rechartedIncidence h w
      (∀ i,actualCircuitWedgeGramMap X (finRotate _) a i (flatNormalizedCircuitData X a)∈compactWedgeClass C μ)→
      (∀ i k l,‖a*(X i).after.directionCoeffs (normalizedWedgeFrame (P.rechartedPlane h w) a (X i).ray (X (finRotate _ i)).ray k) l‖≤A)→
      ‖originalRetainedNormalizedEnergy G n h t a-flatNormalizedCircuitData X a‖≤δ→
      ∀ i,(actualHingePlane R n h).edgeTangentDet ((R.registry n).indexedIncidence h i).after
        (G.squaredEdges n (R.incidentCell n h i) t)≠0 := by
  obtain ⟨r,r0,strict,_⟩ := compactWedgeClass_uniform_ambient C μ hμ false
  let B := 24*A^2
  have B0 : 0≤B := by unfold B; positivity
  have D : 0<1+B := by linarith only [B0]
  let δ := r/(1+B)
  have rad : B*δ≤r := by
    unfold δ
    rw [←mul_div_assoc,div_le_iff₀ D]
    nlinarith only [r0.le]
  refine ⟨δ,div_pos r0 D,?_⟩
  intro P G h w t a ha X flat coef near i
  let Z := originalRetainedNormalizedEnergy G n h t a
  let L := actualCircuitWedgeGramMap X (finRotate _) a i
  have Lb : ‖L‖≤B :=
    actualCircuitWedgeGramMap_norm_bound X (finRotate _) a A A0 i (coef i)
  have T : L Z∈cthickening r (compactWedgeClass C μ) := by
    apply mem_cthickening_of_dist_le _ (L (flatNormalizedCircuitData X a)) _ _ (flat i)
    rw [dist_eq_norm,←map_sub]
    exact ((L.le_opNorm _).trans (mul_le_mul Lb near (norm_nonneg _) B0)).trans rad
  have S : wedgeTangentDet (L Z)≠0 := (strict T).1
  have e : a^2 • Z i=G.squaredEdges n (R.incidentCell n h i) t := by
    change a^2 • ((a^2)⁻¹ • G.squaredEdges n (R.incidentCell n h i) t)=_
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),one_smul]
  have D := actual_normalized_wedge_tangentDet_read X (finRotate _) a i Z
  change wedgeTangentDet (actualCircuitWedgeGramMap X (finRotate _) a i Z)≠0 at S
  rw [D,e] at S
  have det := actual_same_vertices_edgeTangentDet ((R.registry n).indexedIncidence h i) (X i) Ξ
    (P.recharted_incidence_after_vertices h w i) (P.recharted_triangle_vertices h w)
    (G.squaredEdges n (R.incidentCell n h i) t)
  exact det ▸ (fun h0=>S (by rw [h0,mul_zero]))

#print axioms actual_same_vertices_edgeTangentDet
#print axioms actual_normalized_wedge_tangentDet_read
#print axioms actual_original_retained_tangent_strict_from_normalized_nearness
end
end SAQG.Sections.Gravity.ReggeInterpolation
