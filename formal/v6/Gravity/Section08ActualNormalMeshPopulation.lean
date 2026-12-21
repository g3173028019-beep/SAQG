import Gravity.Section08ActualNormalInverseControl
import Gravity.ReggePhysicalWeakLimit
import Gravity.Section08OriginalCollarWeakIdentity

/-! The oriented local chart mesh can now be populated from literal
registered cell shapes and one actual normal coordinate ball, not
from given vertex-Jacobian closeness. All constants precede all levels. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2900000

theorem AffineCell.actual_registered_vertex_drift_from_residual_secants
    (S : AffineCell) (hS : 0<S.h) (Ψ : Coord→Coord) (C d : ℝ) (hC : 0≤C) (hd : 0≤d)
    (shape : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (sec : ∀ i : Fin 4,
      ‖Ψ (S.vertex (some i))-Ψ (S.vertex none)-(S.vertex (some i)-S.vertex none)‖≤
        d*‖S.vertex (some i)-S.vertex none‖) :
    ‖S.vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord‖≤4*C*d := by
  have E := S.vertexJacobian_approx_of_secants hS Ψ (ContinuousLinearMap.id ℝ Coord)
    C (d/S.h) hC (div_nonneg hd hS.le) shape (fun i=>by
      change ‖Ψ (S.vertex (some i))-Ψ (S.vertex none)-(S.vertex (some i)-S.vertex none)‖≤(d/S.h)*S.h^2
      exact ((sec i).trans (mul_le_mul_of_nonneg_left (S.side_length_le none (some i)) hd)).trans_eq
        (by field_simp [hS.ne']))
  exact E.trans_eq (by field_simp [hS.ne'])

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem original_actual_oriented_restricted_mesh_from_common_tolerance (R : PhysicalFiniteRefinement Q T E H)
    (m : ℝ) (hm : 0<m) :
    ∃ ε>0,∀ n (K : Q n→Prop) (Ψ : Coord→Coord),
      (∀ q : {q : Q n // K q},∀ j u,m*(R.cell n q.1).S.h^2*‖u‖^2≤
        lorentz (((R.cell n q.1).S.boundaryProperParam j).tangent u) (((R.cell n q.1).S.boundaryProperParam j).tangent u))→
      (∀ q : {q : Q n // K q},‖(R.cell n q.1).S.vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord‖≤ε)→
      Nonempty (ActualOrientedLocalMesh R n K Ψ) := by
  classical
  obtain ⟨ε,hε,μ,hμ,B,hB,paths⟩ := actual_spacelike_cell_path_from_identity m hm
  refine ⟨ε,hε,?_⟩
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
  refine ⟨⟨C,A,⟨vertices,A0,AT⟩,fun s hs t=>(P t).paired s hs,fun s hs q i=>V q s hs i,?_,?_⟩⟩
  · intro s hs t
    rw [←(J t).future_cell,originalLocalChartUnderlyingCell_of_registered R n K C s (fu t)]
    exact ((P t).paired s hs).future_cell.symm
  · intro s hs t
    rw [←(J t).past_cell,originalLocalChartUnderlyingCell_of_registered R n K C s (pa t)]
    exact ((P t).paired s hs).past_cell.symm

theorem original_populates_actual_oriented_normal_mesh
    (G : PhysicalGeodesicHistory R) (A : UniformCausalShape R)
    (C Γmax : ℝ) (hC : 0≤C) (hΓ : 0≤Γmax)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    ∃ r₀>0,∀ t c,‖G.Γ (t,c)‖≤Γmax→∀ r>0,r≤r₀→
      ∃ Ψ : Coord→Coord,
        Ψ c=0 ∧
        (∀ y∈closedBall c (r/2),‖Ψ y‖≤(2/3:ℝ)*r ∧ quadraticMetricChart (G.Γ (t,c)) c (Ψ y)=y) ∧
        (∀ y∈ball c (r/2),ContDiffAt ℝ ∞ Ψ y) ∧
        (∀ y∈closedBall c (r/2),∀ z∈closedBall c (r/2),
          ‖Ψ y-Ψ z-(y-z)‖≤(4/3:ℝ)*(‖G.Γ (t,c)‖*r)*‖y-z‖) ∧
        (∀ n,Nonempty (ActualOrientedLocalMesh R n (originalCellInCollar R n c (r/2)) Ψ)) := by
  obtain ⟨ε,hε,mesh⟩ := original_actual_oriented_restricted_mesh_from_common_tolerance R A.margin A.margin_pos
  let κ := (4:ℝ)*C*(4/3)*Γmax
  let r₀ := min (1/(4*(Γmax+1))) (ε/(κ+1))
  have κ0 : 0≤κ := by unfold κ; positivity
  have den : 0<κ+1 := by linarith
  have rp : 0<r₀ := lt_min (by positivity) (div_pos hε den)
  refine ⟨r₀,rp,?_⟩
  intro t c hK r hr small
  have γs : ‖G.Γ (t,c)‖*r≤1/4 := by
    have W := (le_div_iff₀ (by positivity : 0<4*(Γmax+1))).mp (small.trans (min_le_left _ _))
    nlinarith only [mul_le_mul_of_nonneg_right hK hr.le,W,hr]
  obtain ⟨Ψ,h0,inv,sm,J⟩ := original_actual_normal_inverse_on_physical_ball (G.Γ (t,c)) c r hr γs
  refine ⟨Ψ,h0,inv,sm,J,?_⟩
  intro n
  apply mesh n _ Ψ (fun q=>A.facet_strict n q.1)
  intro q
  let S := (R.cell n q.1).S
  let d := (4/3:ℝ)*(‖G.Γ (t,c)‖*r)
  have d0 : 0≤d := by unfold d; positivity
  have v (j : Vtx) : S.vertex j∈closedBall c (r/2) :=
    ball_subset_closedBall (q.2 (S.simplex_subset_ball (subset_convexHull ℝ _ ⟨j,rfl⟩)))
  have W := S.actual_registered_vertex_drift_from_residual_secants (R.cell n q.1).size_pos Ψ C d hC d0 (shape n q.1)
    (fun i=>J _ (v (some i)) _ (v none))
  have D : 4*C*d≤κ*r := by
    unfold d κ
    nlinarith only [mul_le_mul_of_nonneg_left hK (show 0≤(4:ℝ)*C*(4/3)*r by positivity)]
  have M := (le_div_iff₀ den).mp (small.trans (min_le_right _ _))
  exact W.trans (D.trans (by nlinarith only [M,hr]))

#print axioms AffineCell.actual_registered_vertex_drift_from_residual_secants
#print axioms original_actual_oriented_restricted_mesh_from_common_tolerance
#print axioms original_populates_actual_oriented_normal_mesh
end
end SAQG.Sections.Gravity.ReggeInterpolation
