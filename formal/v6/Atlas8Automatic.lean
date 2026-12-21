import Atlas8Physical

/-! §8. Automatic registered local comparison. The allowed frame tilt
depends only on the original mesh shape. No weak convergence, defect
estimate, test atlas, physical star record or fitted comparison is input. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes GeodesicBVP GeodesicRescaled
open scoped BigOperators Topology ContDiff Function
noncomputable section
set_option maxHeartbeats 6900000
set_option synthInstance.maxSize 840
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem automatic_fitted_local_comparison_uniform [∀ n,Fintype (Q n)]
    (C : ℝ) (Cp : 0<C) (A : UniformCausalShape R)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C) :
    ∃ η>0,∀ (G : PhysicalGeodesicHistory R) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (τ : ℝ),0<τ →
      ∀ (U : Set Coord),IsCompact U → (∀ n,R.domain n⊆U) →
      ∀ a : ℕ→ℝ,(∀ n,0≤a n) → Tendsto a atTop (𝓝 0) → (∀ n q,(R.cell n q).S.h≤a n) →
      HasCompactSupport φ → ContDiff ℝ 5 G.g → ContDiff ℝ 5 G.Γ → (∀ n h,z n h∈solid 2) →
      InteriorConformingTail R φ → ∀ tol≥0,tol≤η → FittedLocalComparison G z φ a τ tol := by
  classical
  obtain ⟨e,ep,μ,μp,b,bp,mesh⟩ := fitted_mesh_uniform A C Cp shape
  let η := min (1/8:ℝ) (min e (1/2)/(16*C))
  have en : 0<min e (1/2) := lt_min ep (by norm_num)
  have den : 0<16*C := by positivity
  have ηp : 0<η := lt_min (by norm_num) (div_pos en den)
  have e1 : η≤1/8 := min_le_left _ _
  have e2 : η*(16*C)≤min e (1/2) := (le_div_iff₀ den).1 (min_le_right _ _)
  refine ⟨η,ηp,?_⟩
  intro G z φ τ τ0 U hU scope a a0 vanish hs compact g5 Γ5 hz interior tol tol0 tolη
  obtain ⟨ρ,ρp,old⟩ := interior
  obtain ⟨N,NU⟩ := hU.bddAbove_image (show ContinuousOn (fun x : Coord=>‖x‖) U from continuous_norm.continuousOn)
  have bound (n : ℕ) (q : Q n) (x : Coord) (hx : x∈(R.cell n q).S.physicalSimplex) : ‖x‖≤max N 0 :=
    (NU (mem_image_of_mem _ (scope n (mem_iUnion.mpr ⟨q,hx⟩)))).trans (le_max_left _ _)
  obtain ⟨W⟩ := original_common_primitive_BVP_chart G.Γ G.g Γ5 g5 G.metric_symm τ (max N 0) 1 1
    τ0.le (le_max_right _ _) zero_le_one zero_le_one
  obtain ⟨L,ft⟩ := compact.bddAbove_image (show ContinuousOn (fun x : Coord=>‖x‖) (tsupport φ) from continuous_norm.continuousOn)
  obtain ⟨K,_,K0,_,conn,_⟩ := actual_compact_chart_spatial_bounds G.Γ (Γ5.of_le (by norm_num)) τ L
  have hK : 0<K+1 := by positivity
  intro t ht m _
  obtain ⟨B,pop⟩ := fitted_star_family A Cp bp μp shape hz vanish hs compact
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
  let charts : ∀ n,FittedMesh R n c X.Ξ r C b μ :=
    fun n=>Classical.choice (mesh n G t c (P.J j) m D r tol X rp tol0 d2)
  have family := stars r rp rS' c (P.physical j) (P.J j) (P.inverseBound j) (P.frame j) m D tol X charts
  refine registered_linear_from_fitted_stars P j Cp.le bp D0 rp tol0 shape U hU scope a0 vanish hs hz ?_
    ⟨d2.trans (min_le_right _ _),d1⟩ charts family
  filter_upwards [old] with n ok
  exact ⟨(closedBall_subset_closedBall (by linarith only [rp,rρ])).trans (ok.1 c (P.physical j)),ok.2.1,
    fun f x hx y hy=>(show r/32≤ρ by linarith only [rp,rρ]).trans (ok.2.2 f x hx y hy)⟩

#print axioms automatic_fitted_local_comparison_uniform
end
end SAQG.Sections.Gravity.ReggeInterpolation
