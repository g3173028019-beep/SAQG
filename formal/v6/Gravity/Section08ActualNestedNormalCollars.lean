import Gravity.Section08ActualNormalUnionPopulation

/-! Literal nested source collars populate the actual charted coverage
and true disjoint-interior fields, for sufficiently fine source meshes.
The outer collar is used only to obtain the continuous affine map;
its unrelated boundary and stars are not registered in the inner field. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes
open scoped BigOperators Topology NNReal Function
noncomputable section
set_option maxHeartbeats 3500000

variable {Q T E H : ℕ→Type} (R : PhysicalFiniteRefinement Q T E H) (n : ℕ)

theorem original_actual_nested_normal_collar_geometry [Finite (Q n)]
    (c : Coord) (r a C ε : ℝ) (hr : 0<r) (ha : 0≤a) (ac : a≤r/32) (hC : 0≤C)
    (hε : 0≤ε) (e₁ : 4*C*ε≤1/2) (e₂ : ε≤1/3)
    (size : ∀ q,(R.cell n q).S.h≤a)
    (shape : ∀ q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (chartDomain : closedBall c (r/4)⊆R.domain n)
    (faces : ∀ v w x,x∈(R.cell n v).S.physicalSimplex→x∈(R.cell n w).S.physicalSimplex→
      x∈convexHull ℝ (Set.range (R.cell n v).S.vertex∩Set.range (R.cell n w).S.vertex))
    (φ w : Coord→ℝ) (inside : tsupport φ⊆ball c (r/8))
    (Ψ : Coord→Coord) (mapped : tsupport w⊆Ψ '' tsupport φ)
    (quadInverseResidual : ∀ y∈closedBall c (r/2),∀ z∈closedBall c (r/2),
      ‖Ψ y-Ψ z-(y-z)‖≤ε*‖y-z‖)
    (P : ActualOrientedLocalMesh R n (originalCellInCollar R n c (r/4)) Ψ) :
    (tsupport w⊆⋃ q,((P.cellPath q 1).S).physicalSimplex) ∧
    Pairwise (Disjoint on fun q=>interior ((P.cellPath q 1).S).physicalSimplex) := by
  let O := {q : Q n // originalCellInCollar R n c (r/2) q}
  let I := {q : Q n // originalCellInCollar R n c (r/4) q}
  let S := fun q : O=>(R.cell n q.1).S
  let T := fun q : I=>(P.cellPath q 1).S
  let i : I↪O := ⟨fun q=>⟨q.1,q.2.trans (ball_subset_ball (by linarith))⟩,fun _ _ h=>Subtype.ext (congrArg (fun q : O=>q.1) h)⟩
  have hBall (q : Q n) (x : Coord) (hx : x∈(R.cell n q).S.physicalSimplex) :
      x∈closedBall (R.cell n q).S.base (R.cell n q).S.h :=
    (R.cell n q).S.simplex_subset_ball ((R.cell n q).S.physicalSimplex_eq_registeredHull ▸ hx)
  have inc (q : I) : (S (i q)).physicalSimplex⊆closedBall c (r/4) :=
    fun x hx=>ball_subset_closedBall (q.2 (hBall q.1 x hx))
  have upper (q : O) (x : Coord) (hx : x∈(S q).physicalSimplex) : x∈closedBall c (r/2) :=
    ball_subset_closedBall (q.2 (hBall q.1 x hx))
  have v (q : O) (j : Vtx) : (S q).vertex j∈closedBall c (r/2) := by
    apply upper q
    rw [(S q).physicalSimplex_eq_registeredHull]
    exact subset_convexHull ℝ _ ⟨j,rfl⟩
  have b (q : O) : (S q).base∈closedBall c (r/2) := by
    have h := v q none
    simpa [AffineCell.vertex,refVertex] using h
  have outer (x : Coord) (hx : x∈closedBall c (r/4)) : ∃ q : O,x∈(S q).physicalSimplex := by
    obtain ⟨q,hq⟩ := mem_iUnion.mp (chartDomain hx)
    have xx : x∈ball c (3*r/8) := by
      rw [mem_closedBall] at hx
      exact mem_ball.mpr (hx.trans_lt (by linarith))
    have keep := original_affine_cell_retained_by_inner_ball c x (3*r/8) (r/2) a (by linarith)
      (R.cell n q).S (size q) xx (hBall q x hq)
    exact ⟨⟨q,keep⟩,hq⟩
  have cover (x : Coord) (hx : x∈tsupport φ) : closedBall x (r/16)⊆⋃ j : I,(S (i j)).physicalSimplex := by
    intro y hy
    have H := dist_triangle y x c
    have hyn := mem_closedBall.mp hy
    have hxn := mem_ball.mp (inside hx)
    have Y : y∈ball c (3*r/16) := mem_ball.mpr (by linarith)
    obtain ⟨q,hq⟩ := mem_iUnion.mp (chartDomain (ball_subset_closedBall (ball_subset_ball (by linarith) Y)))
    have keep := original_affine_cell_retained_by_inner_ball c y (3*r/16) (r/4) a (by linarith)
      (R.cell n q).S (size q) Y (hBall q y hq)
    exact mem_iUnion.mpr ⟨⟨q,keep⟩,hq⟩
  have dr (q : O) : ‖(S q).vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord‖≤((1/2:ℝ≥0):ℝ) :=
    ((S q).actual_registered_vertex_drift_from_residual_secants (R.cell n q.1).size_pos Ψ C ε hC hε (shape q.1)
      (fun j=>quadInverseResidual _ (v q (some j)) _ (v q none))).trans (by simpa using e₁)
  have X (j : I) (k : Vtx) : (T j).vertex k=Ψ ((S (i j)).vertex k) := by
    change (P.cellPath j 1).S.vertex k=Ψ ((R.cell n j.1).S.vertex k)
    simpa [actualAffineChartPath] using P.same_vertices 1 (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩) j k
  have fit : (((1/2:ℝ≥0):ℝ)+ε)*a≤(1-((1/2:ℝ≥0):ℝ))*(r/16) := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right e₂ ha,ac,hr]
  have W := original_actual_normal_union_contains_test_and_gives_disjoint_interiors S T i Ψ
    (closedBall c (r/4)) (tsupport φ) (convex_closedBall _ _) (1/2) (by norm_num) ε (r/16) a ha hε
    (by positivity) fit (fun q=>(R.cell n q.1).size_pos) (fun q=>size q.1)
    (fun v w ne=>R.interiors_disjoint n (fun z=>ne (Subtype.ext z))) outer inc
    (fun v w=>faces v.1 w.1) dr X cover (fun j x hx=>quadInverseResidual x (upper (i j) x hx) _ (b (i j)))
  exact ⟨mapped.trans W.1,W.2⟩

#print axioms original_actual_nested_normal_collar_geometry
end
end SAQG.Sections.Gravity.ReggeInterpolation
