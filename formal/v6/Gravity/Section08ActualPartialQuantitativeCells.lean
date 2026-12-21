import Gravity.Section08ActualPartialPrimitiveGram
import Gravity.Section08ActualRetainedHingeResponse

/-! Preserve the verified source radius and spacelike reserve through the
actual local oriented construction, including the normalized inverse
shape and same-source physical max-incident scale ratios. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 3700000

variable {Q T E H : ℕ→Type}

theorem original_actual_oriented_quantitative_restricted_mesh (R : PhysicalFiniteRefinement Q T E H)
    (m : ℝ) (hm : 0<m) :
    ∃ ε>0,∃ μ>0,∃ B>0,∀ n (K : Q n→Prop) (Ψ : Coord→Coord),
      (∀ q : {q : Q n // K q},∀ j u,m*(R.cell n q.1).S.h^2*‖u‖^2≤
        lorentz (((R.cell n q.1).S.boundaryProperParam j).tangent u) (((R.cell n q.1).S.boundaryProperParam j).tangent u))→
      (∀ q : {q : Q n // K q},‖(R.cell n q.1).S.vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord‖≤ε)→
      ∃ P : ActualOrientedLocalMesh R n K Ψ,
        (∀ q s,s∈Icc (0:ℝ) 1→(P.cellPath q s).S.h=B*(R.cell n q.1).S.h) ∧
        (∀ q s,s∈Icc (0:ℝ) 1→∀ j v,μ*(P.cellPath q s).S.h^2*‖v‖^2≤
          lorentz (((P.cellPath q s).S.boundaryProperParam j).tangent v)
            (((P.cellPath q s).S.boundaryProperParam j).tangent v)) := by
  classical
  obtain ⟨ε,hε,μ,hμ,B,hB,paths⟩ := actual_spacelike_cell_path_from_identity m hm
  refine ⟨ε,hε,μ,hμ,B,hB,?_⟩
  intro n K Ψ margin drift
  have cells (q : {q : Q n // K q}) := paths (R.cell n q.1) Ψ (margin q) (drift q)
  choose C V S coercive CT using cells
  let M := R.face n
  let T' := M.RetainedPair K
  let fu : T'→{q : Q n // K q} := fun t=>⟨(M.occurrence (.inl (t.1,true))).1,t.2.1⟩
  let pa : T'→{q : Q n // K q} := fun t=>⟨(M.occurrence (.inl (t.1,false))).1,t.2.2⟩
  let ft : T'→Vtx := fun t=>(M.occurrence (.inl (t.1,true))).2
  let pt : T'→Vtx := fun t=>(M.occurrence (.inl (t.1,false))).2
  let J := fun t : T'=>M.interior t.1
  have ν (t : T') : 0<μ*(B*(R.cell n (fu t).1).S.h)^2 :=
    mul_pos hμ (sq_pos_of_pos (mul_pos hB (R.cell n (fu t).1).size_pos))
  let P (t : T') := original_actual_normal_chart_oriented_face_path (J t) Ψ (C (fu t)) (C (pa t))
    (V (fu t)) (V (pa t)) (CT (fu t) (ft t)) (μ*(B*(R.cell n (fu t).1).S.h)^2) (ν t)
    (fun s hs x=>by
      have W := coercive (fu t) s hs (ft t) x
      rw [S (fu t) s hs] at W
      exact W)
  let A := fun s (t : T')=>(P t).face s
  have vertices (s : ℝ) (t : T') (i : FacetLabel) :
      (A s t).facet.toProperParam.vertex i=originalLocalChartTimeMap Ψ s (((R.registry n).A t.1).facet.toProperParam.vertex i) := by
    by_cases hs : s∈Icc (0:ℝ) 1
    · unfold originalLocalChartTimeMap
      rw [ite_eq_left hs]
      exact (P t).vertices s hs i
    · change ((P t).face s).facet.toProperParam.vertex i=_
      rw [(P t).outside s hs]
      unfold originalLocalChartTimeMap
      rw [ite_eq_right hs]
      rfl
  have A0 (t : T') : (A 0 t).facet=((R.registry n).A t.1).facet := (P t).initialFacet
  have AT (t : T') : ContinuousOn (fun s=>(A s t).facet.tangent) (Icc (0:ℝ) 1) :=
    (P t).tangent_continuous
  refine ⟨⟨C,A,⟨vertices,A0,AT⟩,fun s hs t=>(P t).paired s hs,fun s hs q i=>V q s hs i,?_,?_⟩,S,coercive⟩
  · intro s hs t
    rw [←(J t).future_cell,originalLocalChartUnderlyingCell_of_registered R n K C s (fu t)]
    exact ((P t).paired s hs).future_cell.symm
  · intro s hs t
    rw [←(J t).past_cell,originalLocalChartUnderlyingCell_of_registered R n K C s (pa t)]
    exact ((P t).paired s hs).past_cell.symm


theorem AffineCell.same_vertex_image_frame_inverse_bound
    (S T : AffineCell) (hS : 0<S.h) (Ψ : Coord→Coord) (B C L : ℝ) (Bh : 0<B) (hC : 0≤C) (hL : 0≤L)
    (J : Coord≃L[ℝ] Coord) (law : (J : Coord→L[ℝ] Coord)=S.vertexJacobian Ψ)
    (scale : T.h=B*S.h) (vertex : ∀ j,T.vertex j=Ψ (S.vertex j))
    (C₀ : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C) (L₀ : ‖(J.symm : Coord→L[ℝ] Coord)‖≤L) :
    ‖(T.frame.symm : Coord→L[ℝ] Coord)‖≤C*L*B := by
  have axes (i : Fin 4) : T.physicalLinear (refAxis i)=J (S.physicalLinear (refAxis i)) := by
    rw [←S.physical_spoke,←T.physical_spoke,vertex,vertex]
    exact ((show J (S.vertex (some i)-S.vertex none)=S.vertexJacobian Ψ (S.vertex (some i)-S.vertex none) from
      congrArg (fun f : Coord→L[ℝ] Coord=>f _) law).trans (S.vertexJacobian_spoke hS Ψ (some i))).symm
  have H (v : Coord) : T.physicalLinear v=J (S.physicalLinear v) := by
    rw [←refAxis_sum v]
    simp only [map_sum,map_smul,axes]
  have F (x : Coord) : T.frame.symm x=S.frame.symm (J.symm (B • x)) := by
    have W := H (T.frame.symm x)
    change T.h • T.frame (T.frame.symm x)=J (S.h • S.frame (T.frame.symm x)) at W
    rw [T.frame.apply_symm_apply,scale,map_smul,show (B*S.h) • x=S.h • (B • x) by rw [smul_smul,mul_comm]] at W
    have E : B • x=J (S.frame (T.frame.symm x)) := smul_right_injective Coord hS.ne' W
    calc
      T.frame.symm x=S.frame.symm (J.symm (J (S.frame (T.frame.symm x)))) := by simp
      _=_ := by rw [E]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖T.frame.symm x‖≤_
  rw [F]
  have hj : ‖J.symm (B • x)‖≤L*(B*‖x‖) := by
    have e := (J.symm : Coord→L[ℝ] Coord).le_opNorm (B • x)
    have h : ‖B • x‖=B*‖x‖ := by rw [norm_smul,Real.norm_of_nonneg Bh.le]
    rw [h] at e
    exact e.trans (mul_le_mul_of_nonneg_right L₀ (by positivity))
  exact (((S.frame.symm : Coord→L[ℝ] Coord).le_opNorm _).trans (mul_le_mul C₀ hj (norm_nonneg _) hC)).trans_eq (by ring)

#print axioms original_actual_oriented_quantitative_restricted_mesh
#print axioms AffineCell.same_vertex_image_frame_inverse_bound
end
end SAQG.Sections.Gravity.ReggeInterpolation
