import Atlas8Automatic
import Atlas8Interior

/-! §8. The permitted frame tilt is chosen on the original geometric
mesh before the history or even its first admissible mesh level is
selected. The chart construction uses only the old cells at n+k.
In particular it does not extend a short-geodesic history to a long edge. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes GeodesicBVP GeodesicRescaled
open scoped BigOperators Topology ContDiff Function
noncomputable section
set_option maxHeartbeats 6900000
set_option synthInstance.maxSize 840
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem InteriorConformingTail.actualTail {φ : Coord→ℝ}
    (interior : InteriorConformingTail R φ) (k : ℕ) :
    InteriorConformingTail (R.actualTail k) φ := by
  obtain ⟨ρ,rp,ok⟩ := interior
  exact ⟨ρ,rp,(tendsto_add_atTop_nat k).eventually ok⟩

def UniformCausalShape.atFittedTail (A : UniformCausalShape R) (k : ℕ) :
    UniformCausalShape (R.actualTail k) where
  margin := A.margin
  margin_pos := A.margin_pos
  facet_strict n := A.facet_strict (n+k)
  maxStar := A.maxStar
  star_bound n := A.star_bound (n+k)

theorem fitted_tail_mesh_uniform
    (A : UniformCausalShape R) (C : ℝ) (C0 : 0<C)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C) :
    ∃ e>0,∃ μ>0,∃ b>0,∀ (k n : ℕ) (G : PhysicalGeodesicHistory (R.actualTail k)) (t : ℝ) (c : Coord)
      (J : Coord≃L[ℝ]Coord) (m D r τ : ℝ) (X : ActualNormalizedLocalFields G t c J m D r τ),
      0<r→0≤τ→
      (4*C*((4/3:ℝ)*(τ+‖G.Γ (t,c)‖*r))≤min e (1/2))→
      Nonempty (FittedMesh (R.actualTail k) n c X.Ξ r C b μ) := by
  obtain ⟨e,ep,μ,μp,b,bp,build⟩ := original_actual_oriented_quantitative_restricted_mesh R A.margin A.margin_pos
  refine ⟨e,ep,μ,μp,b,bp,?_⟩
  intro k n G t c J m D r τ X rp hp dsmall
  let d := (4/3:ℝ)*(τ+‖G.Γ (t,c)‖*r)
  let K := originalCellInCollar R (n+k) c (r/8)
  have d0 : 0≤d := mul_nonneg (by norm_num) (add_nonneg hp (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) rp.le))
  have vt (q : {q : Q (n+k) // K q}) (j : Vtx) : (R.cell (n+k) q.1).S.vertex j∈closedBall c (r/4) := by
    have h := (R.cell (n+k) q.1).S.simplex_subset_ball (subset_convexHull ℝ _ (show (R.cell (n+k) q.1).S.vertex j∈Set.range (R.cell (n+k) q.1).S.vertex from ⟨j,rfl⟩))
    exact closedBall_subset_closedBall (by linarith only [rp]) (ball_subset_closedBall (q.2 h))
  have dr (q : {q : Q (n+k) // K q}) :
      ‖(R.cell (n+k) q.1).S.vertexJacobian X.Ξ-ContinuousLinearMap.id ℝ Coord‖≤min e (1/2) :=
    ((R.cell (n+k) q.1).S.actual_registered_vertex_drift_from_residual_secants (R.cell (n+k) q.1).size_pos
      X.Ξ C d C0.le d0 (shape (n+k) q.1) (fun i=>X.secant _ (vt q (some i)) _ (vt q none))).trans dsmall
  obtain ⟨P,size,coer⟩ := build (n+k) K X.Ξ (fun q=>A.facet_strict (n+k) q.1) (fun q=>(dr q).trans (min_le_left _ _))
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨⟨P.actualTail R k n,fun q=>size q 1 one,fun q=>coer q 1 one,fun q=>(dr q).trans (min_le_right _ _),?_⟩⟩
  intro q
  let S := (R.cell (n+k) q.1).S
  have V (j : Vtx) : (P.cellPath q 1).S.vertex j=X.Ξ (S.vertex j) :=
    by simpa [actualAffineChartPath] using P.same_vertices 1 one q j
  have L (x : Coord) : (1/2:ℝ)*‖x‖≤‖S.vertexJacobian X.Ξ x‖ := by
    simpa only [show (1:ℝ)-1/2=1/2 by norm_num] using linear_norm_lower_of_close _ (ContinuousLinearMap.id ℝ Coord)
      1 (1/2) ((dr q).trans (min_le_right _ _)) (fun _=>by simp) x
  obtain ⟨Y,law,Yn⟩ := exists_equiv_of_linear_lower (S.vertexJacobian X.Ξ) (1/2) (by norm_num) L
  exact S.same_vertex_image_frame_inverse_bound _ (R.cell (n+k) q.1).size_pos X.Ξ b C 2 bp C0.le (by norm_num)
    Y law (size q 1 one) V (shape (n+k) q.1) (by simpa using Yn)

theorem automatic_fitted_tail_uniform [∀ n,Fintype (Q n)]
    (C : ℝ) (Cp : 0<C) (A : UniformCausalShape R)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C) :
    ∃ η>0,∀ (k : ℕ) (G : PhysicalGeodesicHistory (R.actualTail k)) (z : ∀ n,H (n+k)→Ref 2) (φ : Coord→ℝ) (τ : ℝ),0<τ →
      ∀ (U : Set Coord),IsCompact U → (∀ n,(R.actualTail k).domain n⊆U) →
      ∀ a : ℕ→ℝ,(∀ n,0≤a n) → Tendsto a atTop (𝓝 0) → (∀ n q,((R.actualTail k).cell n q).S.h≤a n) →
      HasCompactSupport φ → ContDiff ℝ 5 G.g → ContDiff ℝ 5 G.Γ → (∀ n h,z n h∈solid 2) →
      InteriorConformingTail (R.actualTail k) φ → ∀ tol≥0,tol≤η → FittedLocalComparison G z φ a τ tol := by
  classical
  obtain ⟨e,ep,μ,μp,b,bp,mesh⟩ := fitted_tail_mesh_uniform A C Cp shape
  let η := min (1/8:ℝ) (min e (1/2)/(16*C))
  have en : 0<min e (1/2) := lt_min ep (by norm_num)
  have den : 0<16*C := by positivity
  have ηp : 0<η := lt_min (by norm_num) (div_pos en den)
  have e1 : η≤1/8 := min_le_left _ _
  have e2 : η*(16*C)≤min e (1/2) := (le_div_iff₀ den).1 (min_le_right _ _)
  refine ⟨η,ηp,?_⟩
  intro k G z φ τ τ0 U hU scope a a0 vanish hs compact g5 Γ5 hz interior tol tol0 tolη
  let inst : ∀ n,Fintype (Q (n+k)) := fun n=>inferInstance
  let Rk := R.actualTail k
  have shapeK (n : ℕ) := shape (n+k)
  obtain ⟨ρ,ρp,old⟩ := interior
  obtain ⟨N,NU⟩ := hU.bddAbove_image (show ContinuousOn (fun x : Coord=>‖x‖) U from continuous_norm.continuousOn)
  have bound (n : ℕ) (q : Q (n+k)) (x : Coord) (hx : x∈(Rk.cell n q).S.physicalSimplex) : ‖x‖≤max N 0 :=
    (NU (mem_image_of_mem _ (scope n (mem_iUnion.mpr ⟨q,hx⟩)))).trans (le_max_left _ _)
  obtain ⟨W⟩ := original_common_primitive_BVP_chart G.Γ G.g Γ5 g5 G.metric_symm τ (max N 0) 1 1
    τ0.le (le_max_right _ _) zero_le_one zero_le_one
  obtain ⟨L,ft⟩ := compact.bddAbove_image (show ContinuousOn (fun x : Coord=>‖x‖) (tsupport φ) from continuous_norm.continuousOn)
  obtain ⟨K,_,K0,_,conn,_⟩ := actual_compact_chart_spatial_bounds G.Γ (Γ5.of_le (by norm_num)) τ L
  have hK : 0<K+1 := by positivity
  intro t ht m _
  obtain ⟨B,pop⟩ := fitted_star_family (A.atFittedTail k) Cp bp μp shapeK hz vanish hs compact
    (g5.of_le (by norm_num)) (Γ5.of_le (by norm_num)) ht W bound
  refine ⟨b,bp.le,B,?_⟩
  intro δ δp
  obtain ⟨rS,rSp,stars⟩ := pop δ δp
  let r₀ := min rS (min ρ (η/(K+1)))
  have r₀p : 0<r₀ := lt_min rSp (lt_min ρp (div_pos ηp hK))
  refine ⟨r₀,r₀p,?_⟩
  intro D D0 r rp rr P j
  let c := P.center j
  let X := P.localField j
  let d := (4/3:ℝ)*(tol+‖G.Γ (t,c)‖*r)
  have rS' : r≤rS := rr.trans (min_le_left _ _)
  have rρ := (rr.trans (min_le_right _ _)).trans (min_le_left _ _)
  have rη := (le_div_iff₀ hK).1 ((rr.trans (min_le_right _ _)).trans (min_le_right _ _))
  have cK := conn t c ht (ft (mem_image_of_mem _ (P.physical j)))
  have cr : ‖G.Γ (t,c)‖*r≤η := (mul_le_mul_of_nonneg_right cK rp.le).trans (by nlinarith only [rp,rη])
  have d1 : d≤1/3 := by unfold d; linarith only [tolη,cr,e1]
  have dm : d≤4*η := by unfold d; linarith only [tolη,cr,ηp]
  have d2 : 4*C*d≤min e (1/2) :=
    ((mul_le_mul_of_nonneg_left dm (show 0≤4*C by positivity)).trans_eq (by ring : 4*C*(4*η)=η*(16*C))).trans e2
  let charts : ∀ n,FittedMesh Rk n c X.Ξ r C b μ :=
    fun n=>Classical.choice (mesh k n G t c (P.J j) m D r tol X rp tol0 d2)
  have family := stars r rp rS' c (P.physical j) (P.J j) (P.inverseBound j) (P.frame j) m D tol X charts
  refine registered_linear_from_fitted_stars P j Cp.le bp D0 rp tol0 shapeK U hU scope a0 vanish hs hz ?_
    ⟨d2.trans (min_le_right _ _),d1⟩ charts family
  filter_upwards [old] with n ok
  exact ⟨(closedBall_subset_closedBall (by linarith only [rp,rρ])).trans (ok.1 c (P.physical j)),ok.2.1,
    fun f x hx y hy=>(show r/32≤ρ by linarith only [rp,rρ]).trans (ok.2.2 f x hx y hy)⟩

#print axioms InteriorConformingTail.actualTail
#print axioms UniformCausalShape.atFittedTail
#print axioms fitted_tail_mesh_uniform
#print axioms automatic_fitted_tail_uniform
end
end SAQG.Sections.Gravity.ReggeInterpolation
