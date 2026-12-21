import Atlas8Uniform
import Gravity.Section08ActualNormalPatchPhysicalEstimates

/-! §8. Construct one quantitative oriented mesh on every retained collar.
Only the fine tail will be used for occupancy, clearance and integration. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes GeodesicBVP
open scoped BigOperators Topology ContDiff Function
noncomputable section
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 760
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

/-- The compact test is interior to a conforming family. Only the tail
must cover this collar and clear the original physical boundary. -/
def InteriorConformingTail (R : PhysicalFiniteRefinement Q T E H) (φ : Coord→ℝ) : Prop :=
  ∃ ρ>0,∀ᶠ n in atTop,
    (∀ c∈tsupport φ,closedBall c ρ⊆R.domain n) ∧
    (∀ v w x,x∈(R.cell n v).S.physicalSimplex→x∈(R.cell n w).S.physicalSimplex→
      x∈convexHull ℝ (Set.range (R.cell n v).S.vertex∩Set.range (R.cell n w).S.vertex)) ∧
    (∀ f : E n,∀ x∈tsupport φ,∀ y∈
        (((R.cell n ((R.face n).occurrence (.inr f)).1).S).boundaryProperParam ((R.face n).occurrence (.inr f)).2).embed '' solid 3,
        ρ≤‖y-x‖)

structure FittedMesh (R : PhysicalFiniteRefinement Q T E H) (n : ℕ)
    (c : Coord) (Ξ : Coord→Coord) (r C b μ : ℝ) where
  P : ActualOrientedLocalMesh R n (originalCellInCollar R n c (r/8)) Ξ
  scale : ∀ q,(P.cellPath q 1).S.h=b*(R.cell n q.1).S.h
  coercive : ∀ q j v,μ*(P.cellPath q 1).S.h^2*‖v‖^2≤
    lorentz (((P.cellPath q 1).S.boundaryProperParam j).tangent v)
      (((P.cellPath q 1).S.boundaryProperParam j).tangent v)
  drift : ∀ q : {q : Q n // originalCellInCollar R n c (r/8) q},
    ‖(R.cell n q.1).S.vertexJacobian Ξ-ContinuousLinearMap.id ℝ Coord‖≤1/2
  shape : ∀ q,‖((P.cellPath q 1).S.frame.symm : Coord→L[ℝ]Coord)‖≤C*2*b

theorem fitted_mesh_uniform
    (A : UniformCausalShape R) (C : ℝ) (C0 : 0<C)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C) :
    ∃ e>0,∃ μ>0,∃ b>0,∀ n (G : PhysicalGeodesicHistory R) (t : ℝ) (c : Coord)
      (J : Coord≃L[ℝ]Coord) (m D r τ : ℝ) (X : ActualNormalizedLocalFields G t c J m D r τ),
      0<r→0≤τ→
      (4*C*((4/3:ℝ)*(τ+‖G.Γ (t,c)‖*r))≤min e (1/2))→
      Nonempty (FittedMesh R n c X.Ξ r C b μ) := by
  obtain ⟨e,ep,μ,μp,b,bp,build⟩ := original_actual_oriented_quantitative_restricted_mesh R A.margin A.margin_pos
  refine ⟨e,ep,μ,μp,b,bp,?_⟩
  intro n G t c J m D r τ X rp hp dsmall
  let d := (4/3:ℝ)*(τ+‖G.Γ (t,c)‖*r)
  let K := originalCellInCollar R n c (r/8)
  have d0 : 0≤d := mul_nonneg (by norm_num) (add_nonneg hp (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) rp.le))
  have vt (q : {q : Q n // K q}) (j : Vtx) : (R.cell n q.1).S.vertex j∈closedBall c (r/4) := by
    have h := (R.cell n q.1).S.simplex_subset_ball (subset_convexHull ℝ _ (show (R.cell n q.1).S.vertex j∈Set.range (R.cell n q.1).S.vertex from ⟨j,rfl⟩))
    exact closedBall_subset_closedBall (by linarith only [rp]) (ball_subset_closedBall (q.2 h))
  have dr (q : {q : Q n // K q}) :
      ‖(R.cell n q.1).S.vertexJacobian X.Ξ-ContinuousLinearMap.id ℝ Coord‖≤min e (1/2) :=
    ((R.cell n q.1).S.actual_registered_vertex_drift_from_residual_secants (R.cell n q.1).size_pos
      X.Ξ C d C0.le d0 (shape n q.1) (fun i=>X.secant _ (vt q (some i)) _ (vt q none))).trans dsmall
  obtain ⟨P,size,coer⟩ := build n K X.Ξ (fun q=>A.facet_strict n q.1) (fun q=>(dr q).trans (min_le_left _ _))
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨⟨P,fun q=>size q 1 one,fun q=>coer q 1 one,fun q=>(dr q).trans (min_le_right _ _),?_⟩⟩
  intro q
  let S := (R.cell n q.1).S
  have V (j : Vtx) : (P.cellPath q 1).S.vertex j=X.Ξ (S.vertex j) :=
    by simpa [actualAffineChartPath] using P.same_vertices 1 one q j
  have L (x : Coord) : (1/2:ℝ)*‖x‖≤‖S.vertexJacobian X.Ξ x‖ := by
    simpa only [show (1:ℝ)-1/2=1/2 by norm_num] using linear_norm_lower_of_close _ (ContinuousLinearMap.id ℝ Coord)
      1 (1/2) ((dr q).trans (min_le_right _ _)) (fun _=>by simp) x
  obtain ⟨Y,law,Yn⟩ := exists_equiv_of_linear_lower (S.vertexJacobian X.Ξ) (1/2) (by norm_num) L
  exact S.same_vertex_image_frame_inverse_bound _ (R.cell n q.1).size_pos X.Ξ b C 2 bp C0.le (by norm_num)
    Y law (size q 1 one) V (shape n q.1) (by simpa using Yn)

variable {n : ℕ} {G : PhysicalGeodesicHistory R} {t : ℝ} {c : Coord}
  {J : Coord≃L[ℝ]Coord} {m D r τ C b μ : ℝ}

theorem FittedMesh.collar_fields
    (X : ActualNormalizedLocalFields G t c J m D r τ) (rp : 0<r)
    (L : FittedMesh R n c X.Ξ r C b μ) (bp : 0<b)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (h : H n) (ret : OriginalFullStarRetained R n (originalCellInCollar R n c (r/8)) h) :
    let a := (R.registry n).localHingeScale h
    R.hingeSample z n h∈ball c (r/8) ∧
    ‖(L.P.rechartedPlane h ret).triangle.tangent‖≤(2*b)*a ∧
    ‖(L.P.rechartedPlane h ret).triangle.embed (z n h)-X.Ξ (R.hingeSample z n h)‖≤4*a := by
  intro a
  let i := (R.registry n).headIndex h
  let Y := (R.registry n).indexedIncidence h i
  let Z := L.P.rechartedIncidence h ret i
  let q := originalActiveIncidenceAfterCarrier h ret i
  let F := (actualHingePlane R n h).triangle
  have old : Y.after.h≤a := (R.registry n).indexedAfter_size_le_hingeScale h i
  have ap : 0<a := (R.registry n).localHingeScale_pos h
  have en (v : Ref 2) (hv : v∈solid 2) : F.embed v∈ball c (r/8) := by
    apply q.2
    apply (R.cell n q.1).S.simplex_subset_ball
    rw [original_active_incidence_after_source h ret i]
    exact Y.after.physicalSimplex_eq_registeredHull ▸ Y.triangle_in_after_simplex v hv
  have fit (v : Ref 2) (hv : v∈solid 2) : F.embed v∈closedBall c (r/4) :=
    ball_subset_closedBall (ball_subset_ball (by linarith only [rp]) (en v hv))
  have sz : Z.after.h≤b*a := by
    change (L.P.rechartedIncidence h ret i).after.h≤b*a
    rw [L.P.original_active_incidence_after_chart h ret i,L.scale,original_active_incidence_after_source h ret i]
    exact mul_le_mul_of_nonneg_left old bp.le
  have st := actual_plane_triangle_tangent_of_one_incident_cell _ Z (b*a) (mul_pos bp ap).le sz
  have st0 : ‖F.tangent‖≤2*a := actual_plane_triangle_tangent_of_one_incident_cell _ Y a ap.le old
  have S := F.actual_whole_face_sample_image_error (L.P.rechartedPlane h ret).triangle X.Ξ
    (z n h) (hz n h) 2 (by norm_num) (L.P.recharted_triangle_vertices h ret)
    (fun j=>X.lip _ (fit _ (reference_vertex_in_solid j)) _ (fit _ (hz n h)))
  exact ⟨en _ (hz n h),st.trans_eq (by ring),S.trans (by linarith only [st0])⟩

#print axioms fitted_mesh_uniform
#print axioms FittedMesh.collar_fields
end
end SAQG.Sections.Gravity.ReggeInterpolation
