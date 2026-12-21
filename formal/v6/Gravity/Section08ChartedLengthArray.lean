import Gravity.Section08ChartedPhysicalLengths

/-! Per-cell transport of all ten signed squared lengths, in the
original labelled registry rather than a new matching length model. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes GeodesicBVP GeodesicEdge GeodesicRescaled
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1450000

variable {Q T E H : ℕ→Type} {R R' : PhysicalFiniteRefinement Q T E H}

structure SamePhysicalChartControl (G : PhysicalGeodesicHistory R)
    (G' : PhysicalGeodesicHistory R') (Ψ : Coord→Coord) (Ω : Set Coord) (t : ℝ) : Prop where
  chart_C2 : ContDiff ℝ 2 Ψ
  open_source : IsOpen Ω
  metric_C1 : ∀ x∈Ω,DifferentiableAt ℝ (fun x=>G.g (t,x)) x
  metric'_C1 : ∀ x∈Ω,DifferentiableAt ℝ (fun x=>G'.g (t,x)) (Ψ x)
  one_metric : ∀ x∈Ω,G.g (t,x)=chartPullbackEdgeMetric (fderiv ℝ Ψ x) (G'.g (t,Ψ x))
  nondeg : ∀ x∈Ω,Function.Injective (G'.g (t,Ψ x))
  local_invertibility : ∀ x∈Ω,Function.Surjective (fderiv ℝ Ψ x)

structure SamePhysicalChartEdgeSize (U V : UniformChart ℝ Coord) (Ψ : Coord→Coord)
    (Ω : Set Coord) (t L B : ℝ) : Prop where
  containment : Metric.closedBall (U.physicalTube t).start
      ((U.physicalTube t).a+(U.physicalTube t).r) ⊆ Ω
  op : ∀ x∈Metric.closedBall (U.physicalTube t).start ((U.physicalTube t).a+(U.physicalTube t).r),
    ‖fderiv ℝ Ψ x‖≤L
  flow : ∀ x∈Metric.closedBall (U.physicalTube t).start ((U.physicalTube t).a+(U.physicalTube t).r),
    ‖fderiv ℝ Ψ x-fderiv ℝ Ψ (U.physicalTube t).start‖≤B*‖x-(U.physicalTube t).start‖
  speed_room : L*(U.physicalTube t).r+
    B*((U.physicalTube t).a+(U.physicalTube t).r)*(U.physicalTube t).a+
    B*(U.physicalTube t).a^2≤(V.physicalTube t).r

theorem PhysicalGeodesicHistory.actual_recharted_registered_squaredEdges
    (G : PhysicalGeodesicHistory R) (G' : PhysicalGeodesicHistory R')
    (n : ℕ) (q : Q n) (t : ℝ) (Ψ : Coord→Coord) (Ω : Set Coord)
    (K : SamePhysicalChartControl G G' Ψ Ω t)
    (vertex : ∀ i,(R'.cell n q).S.vertex i=Ψ ((R.cell n q).S.vertex i))
    (L B : ℝ) (hL : 0≤L) (hB : 0≤B)
    (E : ∀ i j,SamePhysicalChartEdgeSize (G.edge n q i j) (G'.edge n q i j) Ψ Ω t L B) :
    G'.squaredEdges n q t=G.squaredEdges n q t := by
  funext i j
  let U := G.edge n q i j
  let V := G'.edge n q i j
  have H0 : Ψ (U.origin t)=V.origin t := by
    change Ψ ((G.edge n q i j).origin t)=(G'.edge n q i j).origin t
    rw [G.start,G'.start,vertex i]
  have H1 : Ψ (U.origin t+U.scale t • U.direction t)=V.origin t+V.scale t • V.direction t := by
    change Ψ ((G.edge n q i j).origin t+(G.edge n q i j).scale t • (G.edge n q i j).direction t)=
      (G'.edge n q i j).origin t+(G'.edge n q i j).scale t • (G'.edge n q i j).direction t
    rw [G.start,G'.start,G.direction,G'.direction]
    have E (x y : Coord) : x+(y-x)=y := by abel
    rw [E,E,vertex j]
  have Path (s : UnitParam) : U.physicalCurve t s∈Ω := by
    apply (E i j).containment
    rw [←(U.physicalTube_identifies_solved_paths t s).1]
    let D := U.physicalTube t
    change D.solvedCurve s∈Metric.closedBall D.start (D.a+D.r)
    rw [Metric.mem_closedBall,dist_eq_norm]
    have h : D.solvedCurve s=D.pos D.fixed s := by
      change straight D.start D.e s+D.deviation s=_
      rw [D.pos_eq_fixed]
      rfl
    rw [h]
    exact D.pos_bound _ ((D.ball_iff _).mp D.fixed.property) s
  change V.physicalEnergy t=U.physicalEnergy t
  apply U.transported_actual_edge_length V t t Ψ K.chart_C2 H0 H1 _ L B hL hB
    (E i j).op (E i j).flow (E i j).speed_room
  intro s
  have hs := Path s
  change DifferentiableAt ℝ (fun x=>U.g (t,x)) (U.physicalCurve t s) ∧
    DifferentiableAt ℝ (fun x=>V.g (t,x)) (Ψ (U.physicalCurve t s)) ∧ _
  have hg : U.g=G.g := G.metric n q i j
  have hg' : V.g=G'.g := G'.metric n q i j
  have hΓ : U.Γ=G.Γ := G.connection n q i j
  have hΓ' : V.Γ=G'.Γ := G'.connection n q i j
  rw [hg,hg',hΓ,hΓ']
  have N : ∀ᶠ x in 𝓝 (U.physicalCurve t s),x∈Ω := K.open_source.mem_nhds hs
  refine ⟨K.metric_C1 _ hs,K.metric'_C1 _ hs,
    N.mono fun x hx=>K.one_metric x hx,
    G'.metric_symm _,K.nondeg _ hs,K.local_invertibility _ hs,
    G.connection_koszul t _,G'.connection_koszul t _⟩

theorem PhysicalGeodesicHistory.actual_recharted_lengths_with_common_normalization
    (G : PhysicalGeodesicHistory R) (G' : PhysicalGeodesicHistory R')
    (n : ℕ) (q : Q n) (t : ℝ) (Ψ : Coord→Coord) (Ω : Set Coord) (a : ℝ)
    (K : SamePhysicalChartControl G G' Ψ Ω t)
    (vertex : ∀ i,(R'.cell n q).S.vertex i=Ψ ((R.cell n q).S.vertex i))
    (L B : ℝ) (hL : 0≤L) (hB : 0≤B)
    (E : ∀ i j,SamePhysicalChartEdgeSize (G.edge n q i j) (G'.edge n q i j) Ψ Ω t L B) :
    (a^2)⁻¹ • G'.squaredEdges n q t=(a^2)⁻¹ • G.squaredEdges n q t := by
  rw [G.actual_recharted_registered_squaredEdges G' n q t Ψ Ω K vertex L B hL hB E]

#print axioms PhysicalGeodesicHistory.actual_recharted_registered_squaredEdges
#print axioms PhysicalGeodesicHistory.actual_recharted_lengths_with_common_normalization
end
end SAQG.Sections.Gravity.ReggeInterpolation
