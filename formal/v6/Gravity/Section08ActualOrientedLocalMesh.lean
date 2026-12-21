import Gravity.Section08OrientedClosedStarPath
import Gravity.Section08ActualCellRestriction

/-! Closed retained original stars are reconstructed on the genuinely
selected, recharted local mesh. The piecewise affine path carries the
same old and new actual shared geometry, with literal finite face
occurrences and computed sides. No global halo circuit is needed. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2550000

variable {Q T E H : ℕ→Type} (R : PhysicalFiniteRefinement Q T E H) (n : ℕ)

theorem original_physical_cell_injective :
    Function.Injective (fun q : Q n=>(R.cell n q).S) := by
  intro a b hab
  change (R.cell n a).S=(R.cell n b).S at hab
  by_contra neq
  have D := affineCells_AEDisjoint (R.cell n a).S (R.cell n b).S (R.interiors_disjoint n neq)
  change (volume : Measure Coord) ((R.cell n a).S.physicalSimplex∩(R.cell n b).S.physicalSimplex)=0 at D
  rw [←hab,inter_self] at D
  have z : 0<(volume : Measure Coord).real (R.cell n a).S.physicalSimplex := by
    rw [(R.cell n a).S.volume_real_eq_jacobian (R.cell n a).size_pos]
    exact mul_pos ((R.cell n a).S.jacobian_pos (R.cell n a).size_pos) referenceCellVolume_pos
  rw [Measure.real,D,ENNReal.toReal_zero] at z
  exact (lt_irrefl _ z)

def originalLocalChartTimeMap (Ψ : Coord→Coord) (s : ℝ) : Coord→Coord :=
  if s∈Icc (0:ℝ) 1 then actualAffineChartPath Ψ s else id

def originalLocalChartUnderlyingCell (K : Q n→Prop)
    (C : {q : Q n // K q}→ℝ→SpacelikeCell4) (s : ℝ) (S : AffineCell) : AffineCell := by
  classical
  exact if h : ∃ q : {q : Q n // K q},(R.cell n q.1).S=S then (C (Classical.choose h) s).S else S

theorem originalLocalChartUnderlyingCell_of_registered (K : Q n→Prop)
    (C : {q : Q n // K q}→ℝ→SpacelikeCell4) (s : ℝ) (q : {q : Q n // K q}) :
    originalLocalChartUnderlyingCell R n K C s (R.cell n q.1).S=(C q s).S := by
  classical
  unfold originalLocalChartUnderlyingCell
  have E : ∃ r : {q : Q n // K q},(R.cell n r.1).S=(R.cell n q.1).S := ⟨q,rfl⟩
  rw [dite_eq_left E]
  have h := original_physical_cell_injective R n (Classical.choose_spec E)
  rw [show Classical.choose E=q from Subtype.ext h]

structure ActualOrientedLocalMesh (K : Q n→Prop) (Ψ : Coord→Coord) where
  cellPath : {q : Q n // K q}→ℝ→SpacelikeCell4
  facePath : ℝ→(R.face n).RetainedPair K→AdjacentSpacelikeFacet
  path : ActualOrientedClosedStarPath (R.registry n)
    (fun t=>K ((R.face n).occurrence (.inl (t,true))).1 ∧ K ((R.face n).occurrence (.inl (t,false))).1)
    facePath (originalLocalChartTimeMap Ψ)
  pair : ∀ s∈Icc (0:ℝ) 1,∀ t : (R.face n).RetainedPair K,
    TrueInteriorFace (cellPath ⟨((R.face n).occurrence (.inl (t.1,true))).1,t.2.1⟩ s)
      (cellPath ⟨((R.face n).occurrence (.inl (t.1,false))).1,t.2.2⟩ s)
      ((R.face n).occurrence (.inl (t.1,true))).2 ((R.face n).occurrence (.inl (t.1,false))).2 (facePath s t)
  same_vertices : ∀ s∈Icc (0:ℝ) 1,∀ q i,(cellPath q s).S.vertex i=
    actualAffineChartPath Ψ s ((R.cell n q.1).S.vertex i)
  future : ∀ s∈Icc (0:ℝ) 1,∀ t,(facePath s t).future=
    originalLocalChartUnderlyingCell R n K cellPath s ((R.registry n).A t.1).future
  past : ∀ s∈Icc (0:ℝ) 1,∀ t,(facePath s t).past=
    originalLocalChartUnderlyingCell R n K cellPath s ((R.registry n).A t.1).past

theorem original_actual_oriented_restricted_mesh_from_small_chart
    (m : ℝ) (hm : 0<m) :
    ∃ ε>0,∀ (K : Q n→Prop) (Ψ : Coord→Coord),
      (∀ q : {q : Q n // K q},∀ j u,m*(R.cell n q.1).S.h^2*‖u‖^2≤
        lorentz (((R.cell n q.1).S.boundaryProperParam j).tangent u) (((R.cell n q.1).S.boundaryProperParam j).tangent u))→
      (∀ q : {q : Q n // K q},‖(R.cell n q.1).S.vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord‖≤ε)→
      Nonempty (ActualOrientedLocalMesh R n K Ψ) := by
  classical
  obtain ⟨ε,hε,μ,hμ,B,hB,paths⟩ := actual_spacelike_cell_path_from_identity m hm
  refine ⟨ε,hε,?_⟩
  intro K Ψ margin drift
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

theorem ActualOrientedLocalMesh.original_active_star_closed
    {K : Q n→Prop} {Ψ : Coord→Coord} (P : ActualOrientedLocalMesh R n K Ψ)
    (h : H n) (retained : OriginalFullStarRetained R n K h) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    ∀ l,(P.path.incidence h retained l s).after=(P.path.incidence h retained (finRotate _ l) s).before :=
  P.path.actual_closed_cycle h retained (originalLocalChartUnderlyingCell R n K P.cellPath)
    P.future P.past hs

#print axioms original_physical_cell_injective
#print axioms original_actual_oriented_restricted_mesh_from_small_chart
#print axioms ActualOrientedLocalMesh.original_active_star_closed
end
end SAQG.Sections.Gravity.ReggeInterpolation
