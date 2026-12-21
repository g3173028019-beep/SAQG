import Gravity.Section08ActualPartialQuantitativeCells
import Gravity.ReggeRegisteredLiteralMeshMargins

/-! Retained actual incidence provenance and quantitative primitive
star data on the same charted cells. Comparison uses the original
registered max scale, never a new mesh-wide quasiuniformity premise. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 3950000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}
variable {K : Q n→Prop} {Ψ : Coord→Coord}

noncomputable def originalActiveIncidenceAfterCarrier (h : H n) (r : OriginalFullStarRetained R n K h)
    (i : Fin (((R.registry n).walk h).length)) : {q : Q n // K q} :=
  let D := R.registry n
  let M := R.face n
  let e := (actual_charted_closed_star_entry D (fun t=>K (M.occurrence (.inl (t,true))).1 ∧
    K (M.occurrence (.inl (t,false))).1) h r i).1
  let b : Bool := match (D.indexedIncidence h i).side with | .left=>true | .right=>false
  originalRetainedFaceSideCell R n K e b

theorem original_active_incidence_after_source (h : H n) (r : OriginalFullStarRetained R n K h)
    (i : Fin (((R.registry n).walk h).length)) :
    (R.cell n (originalActiveIncidenceAfterCarrier h r i).1).S=((R.registry n).indexedIncidence h i).after := by
  let D := R.registry n
  let M := R.face n
  let e := (actual_charted_closed_star_entry D (fun t=>K (M.occurrence (.inl (t,true))).1 ∧
    K (M.occurrence (.inl (t,false))).1) h r i).1
  let X := D.indexedIncidence h i
  have a : X.A=D.A e.1 := (D.indexedIncidence_facet_label h i).1
  unfold originalActiveIncidenceAfterCarrier
  change (R.cell n (originalRetainedFaceSideCell R n K e (match X.side with | .left=>true | .right=>false)).1).S=X.after
  unfold PlaneIncidence.after
  cases hs : X.side
  · change (R.cell n (M.occurrence (.inl (e.1,false))).1).S=X.A.past
    rw [a]
    exact (M.interior e.1).past_cell
  · change (R.cell n (M.occurrence (.inl (e.1,true))).1).S=X.A.future
    rw [a]
    exact (M.interior e.1).future_cell

theorem ActualOrientedLocalMesh.original_active_incidence_after_chart (P : ActualOrientedLocalMesh R n K Ψ)
    (h : H n) (r : OriginalFullStarRetained R n K h) (i : Fin (((R.registry n).walk h).length)) :
    (P.rechartedIncidence h r i).after=(P.cellPath (originalActiveIncidenceAfterCarrier h r i) 1).S := by
  let D := R.registry n
  let M := R.face n
  let e := (actual_charted_closed_star_entry D (fun t=>K (M.occurrence (.inl (t,true))).1 ∧
    K (M.occurrence (.inl (t,false))).1) h r i).1
  let X := D.indexedIncidence h i
  let Y := P.rechartedIncidence h r i
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hs : Y.side=X.side := P.path.side_preserved h r i one
  have b : Y.A=P.facePath 1 e := rfl
  unfold originalActiveIncidenceAfterCarrier
  change Y.after=(P.cellPath (originalRetainedFaceSideCell R n K e (match X.side with | .left=>true | .right=>false)) 1).S
  unfold PlaneIncidence.after
  rw [hs,b]
  cases Q : X.side
  · exact (P.pair 1 one e).past_cell.symm
  · exact (P.pair 1 one e).future_cell.symm

theorem ActualOrientedLocalMesh.original_active_lower_margins_from_actual_cell
    (P : ActualOrientedLocalMesh R n K Ψ) (h : H n) (r : OriginalFullStarRetained R n K h)
    (i : Fin (((R.registry n).walk h).length)) (a C μ : ℝ) (ha : 0<a) (hC : 0<C) (hμ : 0<μ)
    (coercive : ∀ q j v, μ*(P.cellPath q 1).S.h^2*‖v‖^2≤
      lorentz (((P.cellPath q 1).S.boundaryProperParam j).tangent v) (((P.cellPath q 1).S.boundaryProperParam j).tangent v))
    (size : (P.rechartedIncidence h r i).after.h≤a) (ratio : a≤C*(P.rechartedIncidence h r i).after.h) :
    let X := P.rechartedIncidence h r i
    ActualNormalizedLowerFaceMargins (X.A.lowerChart X.i) (lowerLabel X.i) a (μ/(81*C^2)) := by
  intro X
  let D := R.registry n
  let M := R.face n
  let e := (actual_charted_closed_star_entry D (fun t=>K (M.occurrence (.inl (t,true))).1 ∧
    K (M.occurrence (.inl (t,false))).1) h r i).1
  let b := match (D.indexedIncidence h i).side with | .left=>true | .right=>false
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  let F := P.pair 1 one e
  have A := P.original_active_incidence_after_chart h r i
  change (P.rechartedIncidence h r i).after=(P.cellPath (originalRetainedFaceSideCell R n K e b) 1).S at A
  change ActualNormalizedLowerFaceMargins ((P.facePath 1 e).lowerChart X.i) (lowerLabel X.i) a (μ/(81*C^2))
  apply F.actual_lower_margins_from_literal_cell b X.i a C μ ha hC hμ
  · rw [A] at size
    cases hb : b <;> simpa [hb,originalRetainedFaceSideCell] using size
  · rw [A] at ratio
    cases hb : b <;> simpa [hb,originalRetainedFaceSideCell] using ratio
  · intro w
    cases b
    · exact coercive _ _ w
    · exact coercive _ _ w

theorem actual_retained_primitive_from_source_causal_shape
    (A : UniformCausalShape R) (C B μ : ℝ) (hC : 0<C) (hB : 0<B) (hμ : 0<μ)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    ∃ Cg m Ab : ℝ,0<m ∧ 0≤Ab ∧∀ (P : ActualOrientedLocalMesh R n K Ψ) (_G : PhysicalGeodesicHistory R)
      (h : H n) (r : OriginalFullStarRetained R n K h),
      (∀ q,(P.cellPath q 1).S.h=B*(R.cell n q.1).S.h)→
      (∀ q j v,μ*(P.cellPath q 1).S.h^2*‖v‖^2≤
        lorentz (((P.cellPath q 1).S.boundaryProperParam j).tangent v) (((P.cellPath q 1).S.boundaryProperParam j).tangent v))→
      (∀ q : {q : Q n // K q},‖(R.cell n q.1).S.vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord‖≤1/2)→
      let a := B*(R.registry n).localHingeScale h
      let X := P.rechartedIncidence h r
      ((R.registry n).walk h).length≤A.maxStar ∧ 0<a ∧
      (∀ i,actualCircuitWedgeGramMap X (finRotate _) a i (flatNormalizedCircuitData X a)∈compactWedgeClass Cg m) ∧
      (∀ i k l,‖a*(X i).after.directionCoeffs
        (normalizedWedgeFrame (P.rechartedPlane h r) a (X i).ray (X (finRotate _ i)).ray k) l‖≤Ab) := by
  let C' := max C (C*2*B)
  have C'pos : 0<C' := hC.trans_le (le_max_left _ _)
  have mPos : 0<μ/(81*C'^2) := by positivity
  obtain ⟨Cg,m,Ab,hm,hAb,W⟩ := actual_partial_closed_star_uniform_primitive_Gram C' (μ/(81*C'^2)) C'pos mPos
  refine ⟨Cg,m,Ab,hm,hAb,?_⟩
  intro P G h r scale coercive drift a X
  have aPos : 0<a := mul_pos hB ((R.registry n).localHingeScale_pos h)
  refine ⟨A.star_bound n h,aPos,?_⟩
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have V (q : {q : Q n // K q}) (j : Vtx) : (P.cellPath q 1).S.vertex j=Ψ ((R.cell n q.1).S.vertex j) :=
    by simpa [actualAffineChartPath] using P.same_vertices 1 one q j
  have oldNew (j : Fin (((R.registry n).walk h).length)) :
      (X j).after.h=B*((R.registry n).indexedIncidence h j).after.h := by
    rw [P.original_active_incidence_after_chart h r j,scale,original_active_incidence_after_source h r j]
  have low (j : Fin (((R.registry n).walk h).length)) : (X j).after.h≤a := by
    rw [oldNew]
    exact mul_le_mul_of_nonneg_left ((R.registry n).indexedAfter_size_le_hingeScale h j) hB.le
  have high (j : Fin (((R.registry n).walk h).length)) : a≤C'*(X j).after.h := by
    have E := (R.registry n).indexedAfter_hinge_scale_ratio (R.face n) C hC.le (shape n) h j
    rw [oldNew]
    exact ((mul_le_mul_of_nonneg_left E hB.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hB.le ((R.registry n).indexedIncidence h j).after.h_nonneg))
  have afterShape (j : Fin (((R.registry n).walk h).length)) : ‖((X j).after.frame.symm : Coord→L[ℝ] Coord)‖≤C' := by
    let q := originalActiveIncidenceAfterCarrier h r j
    let S := (R.cell n q.1).S
    have L (x : Coord) : (1/2:ℝ)*‖x‖≤‖S.vertexJacobian Ψ x‖ := by
      simpa only [show (1:ℝ)-1/2=1/2 by norm_num] using linear_norm_lower_of_close _ (ContinuousLinearMap.id ℝ Coord)
        1 (1/2) (drift q) (fun _=>by simp) x
    obtain ⟨J,law,Jn⟩ := exists_equiv_of_linear_lower (S.vertexJacobian Ψ) (1/2) (by norm_num) L
    rw [P.original_active_incidence_after_chart h r j]
    exact (S.same_vertex_image_frame_inverse_bound _ (R.cell n q.1).size_pos Ψ B C 2 hB hC.le (by norm_num)
      J law (scale q) (V q) (shape n q.1) (by simpa using Jn)).trans (le_max_right _ _)
  have strict (j : Fin (((R.registry n).walk h).length)) : SignedGramAngle.orientedArea (X j).ray (X (finRotate _ j)).ray≠0 := by
    have si := G.orientation_registered n h j
    have ne : SignedGramAngle.orientedArea ((R.registry n).indexedIncidence h j).ray
        ((R.registry n).indexedIncidence h (finRotate _ j)).ray≠0 := by
      dsimp only at si
      cases e : G.pos n h j
      · simp only [e,Bool.false_eq_true,ite_false] at si; exact si.ne
      · simp only [e,ite_true] at si; exact si.ne'
    have Q := P.original_oriented_wedge_on_original_branch h r j ne one
    rcases lt_or_gt_of_ne ne with E|E
    · exact (Q.2.mpr E).ne
    · exact (Q.1.mpr E).ne'
  exact W X (finRotate _) a aPos (ActualOrientedLocalMesh.original_active_star_closed R n P h r one)
    strict afterShape high low (fun i=>P.original_active_lower_margins_from_actual_cell h r i a C' μ aPos C'pos hμ coercive (low i) (high i))

#print axioms original_active_incidence_after_source
#print axioms ActualOrientedLocalMesh.original_active_incidence_after_chart
#print axioms ActualOrientedLocalMesh.original_active_lower_margins_from_actual_cell
#print axioms actual_retained_primitive_from_source_causal_shape
end
end SAQG.Sections.Gravity.ReggeInterpolation
