import Gravity.Section08ActualNormalizedLocalData
import Gravity.Section08ActualNestedNormalCollars
import Gravity.Section08ActualChartedExterior

/-! Populate the actual finite normal chart from the original conforming
mesh at small enough scale. The already chosen exact normalized scalar
has its whole support covered by disjoint-interior recharted cells;
every nonzero original sampled hinge has its complete retained star. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP SimplexStokes Function
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 710

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem original_actual_normalized_chart_mesh_occupancy
    (A : UniformCausalShape R) (C : ℝ) (C0 : 0≤C)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    ∃ ε>0,∃ μ>0,∃ B>0,∀ n, ∀ [Finite (Q n)],
      ∀ (G : PhysicalGeodesicHistory R) (t : ℝ) (c : Coord) (J : Coord≃L[ℝ]Coord) (m D r τ : ℝ)
        (X : ActualNormalizedLocalFields G t c J m D r τ) (a : ℝ),
      0<r → 0≤a → a≤r/64 → 0≤τ →
      (let d := (4/3:ℝ)*(τ+‖G.Γ (t,c)‖*r); 4*C*d≤min ε (1/2) ∧ d≤1/3) →
      (∀ q,(R.cell n q).S.h≤a) →
      closedBall c (r/8)⊆R.domain n →
      (∀ v w x,x∈(R.cell n v).S.physicalSimplex→x∈(R.cell n w).S.physicalSimplex→
        x∈convexHull ℝ (Set.range (R.cell n v).S.vertex∩Set.range (R.cell n w).S.vertex)) →
      ∀ (φ w : Coord→ℝ),tsupport φ⊆ball c (r/16)→tsupport w⊆X.Ξ '' tsupport φ→
      ∃ P : ActualOrientedLocalMesh R n (originalCellInCollar R n c (r/8)) X.Ξ,
        (∀ q s,s∈Icc (0:ℝ) 1→(P.cellPath q s).S.h=B*(R.cell n q.1).S.h) ∧
        (∀ q s,s∈Icc (0:ℝ) 1→∀ j v,μ*(P.cellPath q s).S.h^2*‖v‖^2≤
          lorentz (((P.cellPath q s).S.boundaryProperParam j).tangent v)
            (((P.cellPath q s).S.boundaryProperParam j).tangent v)) ∧
        (tsupport w⊆⋃ q,((P.cellPath q 1).S).physicalSimplex) ∧
        Pairwise (Disjoint on fun q=>interior ((P.cellPath q 1).S).physicalSimplex) ∧
        (∀ (z : ∀ n,H n→Ref 2) (h : H n),z n h∈solid 2→φ (R.hingeSample z n h)≠0→
          OriginalFullStarRetained R n (originalCellInCollar R n c (r/8)) h) := by
  obtain ⟨ε,e0,μ,m0,B,b0,construct⟩ :=
    original_quantitative_mesh_from_normalized_master_secants R A.margin C A.margin_pos C0 shape
  refine ⟨ε,e0,μ,m0,B,b0,?_⟩
  intro n finite G t c J m D r τ X a r0 a0 ar τ0 ns size U faces φ w φW target
  let keep := originalCellInCollar R n c (r/8)
  let d := (4/3:ℝ)*(τ+‖G.Γ (t,c)‖*r)
  have d0 : 0≤d := by
    unfold d
    exact mul_nonneg (by norm_num) (add_nonneg τ0 (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) r0.le))
  have NS : 4*C*d≤min ε (1/2) ∧ d≤1/3 := ns
  have v (q : {q : Q n // keep q}) (j : Vtx) : (R.cell n q.1).S.vertex j∈closedBall c (r/4) := by
    have h : (R.cell n q.1).S.vertex j∈closedBall (R.cell n q.1).S.base (R.cell n q.1).S.h :=
      (R.cell n q.1).S.simplex_subset_ball (subset_convexHull ℝ _ ⟨j,rfl⟩)
    exact closedBall_subset_closedBall (by linarith only [r0]) (ball_subset_closedBall (q.2 h))
  obtain ⟨P,ps,pm⟩ := construct n keep X.Ξ c r d d0 (NS.1.trans (min_le_left _ _))
    (fun q=>A.facet_strict n q.1) v X.secant
  have nr : 0<r/2 := half_pos r0
  have rk : (r/2)/4=r/8 := by ring
  have rw : (r/2)/8=r/16 := by ring
  have rr : (r/2)/2=r/4 := by ring
  have am : a≤(r/2)/32 := by linarith only [ar]
  have NX : tsupport w⊆⋃ q,((P.cellPath q 1).S).physicalSimplex ∧
      Pairwise (Disjoint on fun q=>interior ((P.cellPath q 1).S).physicalSimplex) := by
    have H := original_actual_nested_normal_collar_geometry R n c (r/2) a C d nr a0 am C0 d0
      (NS.1.trans (min_le_right _ _)) NS.2 size (shape n)
    rw [rk,rw,rr] at H
    exact H U faces φ w φW X.Ξ target X.secant P
  refine ⟨P,ps,pm,NX.1,NX.2,?_⟩
  intro z h hz no
  exact original_nonzero_sample_has_full_retained_star R n c (r/16) (r/8) a
    (by linarith only [ar,r0.le]) size φ φW z h hz no

#print axioms original_actual_normalized_chart_mesh_occupancy
end
end SAQG.Sections.Gravity.ReggeInterpolation
