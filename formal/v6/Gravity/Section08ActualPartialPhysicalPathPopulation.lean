import Gravity.Section08ActualPartialGramPopulation
import Gravity.Section08ActualRetainedEdgePathError

/-! Every edge error used by an actual retained star is furnished by
its very same original geodesic history, pulled through the genuine
normal chart and compared to the actual target straight moment. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes GeodesicRescaled GeodesicBVP
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2900000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}
variable {K : Q n→Prop} {Ψ : Coord→Coord}

def actualRetainedOriginalEdge (G : PhysicalGeodesicHistory R) (h : H n)
    (i : Fin (((R.registry n).walk h).length)) (j k : Vtx) :=
  G.edge n (R.incidentCell n h i) j k

structure ActualRetainedEdgeNormalTube (P : ActualOrientedLocalMesh R n K Ψ) (G : PhysicalGeodesicHistory R)
    (h : H n) (ret : OriginalFullStarRetained R n K h) (s : ℝ)
    (g' : Coord→EdgeMetric Coord) (Γ' : Coord→Connection Coord) (a κ M : ℝ)
    (i : Fin (((R.registry n).walk h).length)) (j k : Vtx) where
  chart : ContDiff ℝ 2 Ψ
  metricContinuous : Continuous g'
  metricSymmetric : ∀ x,SymEdge (g' x)
  geom : ∀ t : UnitParam,
    let U := actualRetainedOriginalEdge G h i j k
    let x := U.physicalCurve s t
    let g := fun x=>U.g (s,x)
    DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ g' (Ψ x) ∧
    (∀ᶠ z in 𝓝 x,g z=chartPullbackEdgeMetric (fderiv ℝ Ψ z) (g' (Ψ z))) ∧
    (∀ b c,g' (Ψ x) b c=g' (Ψ x) c b) ∧ Function.Injective (g' (Ψ x)) ∧
    Function.Surjective (fderiv ℝ Ψ x) ∧ MetricKoszulAt g (fun y=>U.Γ (s,y)) x ∧
    MetricKoszulAt g' Γ' (Ψ x)
  chord : let S := (P.rechartedIncidence h ret i).after; ‖S.vertex k-S.vertex j‖≤a
  base : ‖g' ((P.rechartedIncidence h ret i).after.vertex j)‖≤M
  speed : ∀ t : UnitParam,‖(actualRetainedOriginalEdge G h i j k).retainedChartVelocity s Ψ t‖≤a
  conn : ∀ t : UnitParam,‖Γ' ((actualRetainedOriginalEdge G h i j k).retainedChartCurve s Ψ t)‖≤κ
  lip : ∀ t : UnitParam,
    let S := (P.rechartedIncidence h ret i).after
    let γ := (actualRetainedOriginalEdge G h i j k).retainedChartCurve s Ψ t
    let σ := straight (S.vertex j) (S.vertex k-S.vertex j) t
    ‖g' γ-g' (S.vertex j)‖≤(κ/2)*‖γ-S.vertex j‖ ∧ ‖g' γ-g' σ‖≤κ*‖γ-σ‖

theorem actual_retained_original_squared_edge_energy_error
    (P : ActualOrientedLocalMesh R n K Ψ) (G : PhysicalGeodesicHistory R)
    (h : H n) (ret : OriginalFullStarRetained R n K h) (s : ℝ)
    (g' : Coord→EdgeMetric Coord) (Γ' : Coord→Connection Coord) (a κ M : ℝ)
    (ha : 0≤a) (hκ : 0≤κ) (small : a*κ≤1)
    (i : Fin (((R.registry n).walk h).length)) (j k : Vtx)
    (V : ActualRetainedEdgeNormalTube P G h ret s g' Γ' a κ M i j k) :
    |G.squaredEdges n (R.incidentCell n h i) s j k-
      physicalMoment (P.rechartedIncidence h ret i).after g' j k|≤(M+4)*a^4*κ^2 := by
  let U := actualRetainedOriginalEdge G h i j k
  let S := (P.rechartedIncidence h ret i).after
  let E := (R.registry n).indexedIncidence h i
  have orig : (R.cell n (R.incidentCell n h i)).S=E.after := R.incidentCell_matches n h i
  have h₀ : Ψ (U.origin s)=S.vertex j := by
    change Ψ ((G.edge n (R.incidentCell n h i) j k).origin s)=_
    rw [G.start,orig]
    exact (P.recharted_incidence_after_vertices h ret i j).symm
  have h₁ : Ψ (U.origin s+U.scale s • U.direction s)=S.vertex k := by
    change Ψ ((G.edge n (R.incidentCell n h i) j k).origin s+
      (G.edge n (R.incidentCell n h i) j k).scale s • (G.edge n (R.incidentCell n h i) j k).direction s)=_
    rw [G.start,G.direction,orig,show E.after.vertex j+(E.after.vertex k-E.after.vertex j)=E.after.vertex k by abel]
    exact (P.recharted_incidence_after_vertices h ret i k).symm
  have W := U.retained_chart_fixed_endpoint_path_error s Ψ V.chart g' Γ' V.metricContinuous V.metricSymmetric
    V.geom a κ M ha hκ small (S.vertex j) (S.vertex k) h₀ h₁ V.chord V.base V.speed V.conn V.lip
  exact W

#print axioms actual_retained_original_squared_edge_energy_error
end
end SAQG.Sections.Gravity.ReggeInterpolation
