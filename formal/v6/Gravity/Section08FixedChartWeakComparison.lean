import Gravity.Section08ActualRechartedHingeResponse
import Gravity.ReggeAdaptiveSampledLimit

/-! At fixed chart radius the true source and recharted action differ
by a vanishing point-sample error; the charted Taylor comparison then
uses the exact adaptive flat weak theorem. The bound is a fixed-chart
result, not the final bounded-overlap radius-to-zero assembly. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes GeodesicRescaled
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2200000

variable {Q T E H : ℕ→Type} {R R' : PhysicalFiniteRefinement Q T E H}
variable [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)]

structure PhysicalRechartedSampleSequence (G : PhysicalGeodesicHistory R)
    (G' : PhysicalGeodesicHistory R') (Ψ : Coord→Coord) (Ω : Set Coord) (t : ℝ)
    (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) where
  chart : SamePhysicalChartControl G G' Ψ Ω t
  reg : ∀ n h,PhysicalChartedHingeRegistry R R' n h Ψ
  vertex : ∀ n q i,(R'.cell n q).S.vertex i=Ψ ((R.cell n q).S.vertex i)
  L : ℝ
  B : ℝ
  hL : 0≤L
  hB : 0≤B
  speed : ∀ n q i j,SamePhysicalChartEdgeSize (G.edge n q i j) (G'.edge n q i j) Ψ Ω t L B
  orient : ∀ n h i,G'.pos n h ((reg n h).mapIndex i)=G.pos n h i
  strict : ∀ n h i,(actualHingePlane R n h).edgeTangentDet (actualHingeIncidence R n h i).after
    (G.squaredEdges n (R.incidentCell n h i) t)≠0
  sample : ∀ n h,z n h∈solid 2
  a : ℕ→ℝ
  nonneg : ∀ n,0≤a n
  vanishes : Tendsto a atTop (𝓝 0)
  sourceShape : ℝ
  chartLip : ℝ
  testLip : ℝ
  areaSize : ℝ
  defectSize : ℝ
  shape_nonneg : 0≤sourceShape
  chart_nonneg : 0≤chartLip
  test_nonneg : 0≤testLip
  area_nonneg : 0≤areaSize
  defect_nonneg : 0≤defectSize
  cellScale : ∀ n q,(R.cell n q).S.h≤a n
  shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤sourceShape
  chart_sample_Lip : ∀ n h i,let P := (actualHingePlane R n h).triangle
    ‖Ψ (P.vertex i)-Ψ (P.embed (z n h))‖≤chartLip*‖P.vertex i-P.embed (z n h)‖
  test_Lip : ∀ x y,|φ x-φ y|≤testLip*‖x-y‖
  area_bound : ∀ n h,|G.hingeArea n h t|≤areaSize*((R.registry n).localHingeScale h)^2
  defect_bound : ∀ n h,|G.hingeDefect n h t|≤defectSize*((R.registry n).localHingeScale h)^2

theorem actual_fixed_chart_test_replacement_vanishes
    (G : PhysicalGeodesicHistory R) (G' : PhysicalGeodesicHistory R')
    (Ψ : Coord→Coord) (Ω : Set Coord) (t : ℝ) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (C : PhysicalRechartedSampleSequence G G' Ψ Ω t z φ)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U) :
    Tendsto (fun n=>G'.sampledAction φ z n t-G.sampledAction (φ ∘ Ψ) z n t) atTop (𝓝 0) := by
  let M := 2*C.testLip*C.chartLip*(2*C.areaSize*C.defectSize)
  let V := physicalAdaptiveCountConstant C.sourceShape*(volume : Measure Coord).real U
  have hM : 0≤M := by unfold M; positivity [C.test_nonneg,C.chart_nonneg,C.area_nonneg,C.defect_nonneg]
  have RB (n : ℕ) : |G'.sampledAction φ z n t-G.sampledAction (φ ∘ Ψ) z n t|≤M*(C.a n*V) := by
    have Q := G.actual_recharted_sampledAction_test_error G' n t Ψ Ω C.chart (C.reg n) (C.vertex n)
      C.L C.B C.hL C.hB (C.speed n) (C.orient n) (C.strict n) z (C.sample n) φ
      (C.a n) C.sourceShape C.chartLip C.testLip C.areaSize C.defectSize
      (C.nonneg n) C.shape_nonneg C.chart_nonneg C.test_nonneg C.area_nonneg C.defect_nonneg
      (C.cellScale n) (C.shape n) (C.chart_sample_Lip n) C.test_Lip (C.area_bound n) (C.defect_bound n)
    exact Q.trans (by
      apply mul_le_mul_of_nonneg_left _ hM
      apply mul_le_mul_of_nonneg_left _ (C.nonneg n)
      apply mul_le_mul_of_nonneg_left (measureReal_mono (scope n) hU.measure_lt_top.ne)
      exact physicalAdaptiveCountConstant_nonneg C.sourceShape)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero,Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) RB (by
    have Hm : Tendsto (fun _ : ℕ=>M) atTop (𝓝 M) := tendsto_const_nhds
    have Hv : Tendsto (fun _ : ℕ=>V) atTop (𝓝 V) := tendsto_const_nhds
    have h := Hm.mul (C.vanishes.mul Hv)
    simpa only [zero_mul,mul_zero] using h)

variable [∀ n,Fintype (T n)] [∀ n,Fintype (E n)] [∀ n,DecidableEq (H n)]

theorem actual_fixed_chart_weak_comparison
    (G : PhysicalGeodesicHistory R) (G' : PhysicalGeodesicHistory R')
    (Ψ : Coord→Coord) (Ω patch : Set Coord) (t : ℝ) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (chart : PhysicalRechartedSampleSequence G G' Ψ Ω t z φ)
    (U U' : Set Coord) (hU : IsCompact U) (hU' : IsCompact U')
    (scope : ∀ n,R.domain n⊆U) (scope' : ∀ n,R'.domain n⊆U')
    (Ashape : UniformCausalShape R') (C L F Step RefB Rem Geo AreaB AreaDelta LinB : ℝ)
    (hC : 0<C) (hL : 0≤L) (hF : 0≤F) (hStep : 0≤Step) (hRef : 0≤RefB)
    (hRem : 0≤Rem) (hGeo : 0≤Geo) (hArea : 0≤AreaB) (hDel : 0≤AreaDelta) (hLin : 0≤LinB)
    (A : PhysicalRefinementTest R' patch φ C)
    (testBound : ∀ n h,|φ (R'.hingeSample z n h)|≤F)
    (hg : ContDiff ℝ 2 (fun x=>G'.g (t,x)))
    (hLip : metricLipschitzOn (fun x=>G'.g (t,x)-flatPairContinuous) patch L)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (MK NK κ : ℝ) (hM : 0≤MK) (hN : 0≤NK) (hκ : 0≤κ)
    (geom : PhysicalAdaptiveTaylorScope R' (fun x=>G'.g (t,x)-flatPairContinuous) z MK NK κ) :
    ∃ ε>0,∃ δ>0,∃ K≥0,∀ r≥0,
      (∀ n h,‖G'.g (t,R'.hingeSample z n h)-flatPairContinuous‖≤ε) →
      (∀ n,PhysicalCircuitSizeInputs G' z n t r δ Step RefB Rem Geo AreaB AreaDelta LinB) →
      ∀ η>0, ∀ᶠ n in atTop,
        |G.sampledAction (φ ∘ Ψ) z n t-
          invariantVolumeFactor*(∫ x,classicalFlatScalar inverseBackground
            (fun y i j=>(G'.g (t,y)-flatPairContinuous) (axis i) (axis j)) x*φ x)|≤K*r^2+η := by
  let p := fun x=>G'.g (t,x)-flatPairContinuous
  let cmp := R'.sampledLinearHingeSum p φ z
  let bulk := invariantVolumeFactor*(∫ x,classicalFlatScalar inverseBackground
    (fun y i j=>p y (axis i) (axis j)) x*φ x)
  have hp : ContDiff ℝ 2 p := hg.sub contDiff_const
  have hS (x u v : Coord) : p x u v=p x v u := by
    change G'.g (t,x) u v-flatPair u v=G'.g (t,x) v u-flatPair v u
    rw [G'.metric_symm,flatPair_comm u v]
  have H1 : Tendsto cmp atTop (𝓝 bulk) :=
    physical_adaptive_sampled_from_affine_cancellation R' patch φ Ashape L C hL hC.le A p hp hS hLip hφ hc
      z MK NK κ chart.testLip hM hN hκ chart.test_nonneg geom chart.test_Lip chart.sample U' hU' scope'
  have H0 := actual_fixed_chart_test_replacement_vanishes G G' Ψ Ω t z φ chart U hU scope
  obtain ⟨ε,hε,δ,hδ,M,hM₀,T⟩ := physical_geodesic_weighted_taylor_sum_from_actual_cancellations
    Ashape G' z φ t C F Step RefB Rem Geo AreaB AreaDelta LinB hC hF hStep hRef
    hRem hGeo hArea hDel hLin A.inverse_shape_bound testBound (hg.differentiable (by norm_num))
  let V := physicalAdaptiveCountConstant C*(volume : Measure Coord).real U'
  have hV : 0≤V := by unfold V; positivity [physicalAdaptiveCountConstant_nonneg C]
  refine ⟨ε,hε,δ,hδ,M*V,mul_nonneg hM₀ hV,fun r hr near all η hη=>?_⟩
  have D (n : ℕ) : |G'.sampledAction φ z n t-cmp n|≤(M*V)*r^2 := by
    have W := T r hr n (near n) (all n)
    rw [G'.centered_taylor_comparison_eq_sampledLinear z φ t hg.continuous flatPairContinuous n] at W
    change |G'.sampledAction φ z n t-cmp n|≤_ at W
    have H := measureReal_mono (scope' n) (hU'.measure_lt_top (μ:= (volume : Measure Coord))).ne
    exact W.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left H (physicalAdaptiveCountConstant_nonneg C)) (by positivity)).trans_eq
      (by unfold V; ring))
  have h00 : ∀ᶠ n in atTop,|G'.sampledAction φ z n t-G.sampledAction (φ ∘ Ψ) z n t|<η/2 := by
    have H := (Metric.tendsto_nhds.mp H0) (η/2) (by positivity)
    simpa only [Real.dist_eq,sub_zero] using H
  have h11 : ∀ᶠ n in atTop,|cmp n-bulk|<η/2 := by
    have H := (Metric.tendsto_nhds.mp H1) (η/2) (by positivity)
    simpa only [Real.dist_eq] using H
  filter_upwards [h00,h11] with n e0 e1
  let O := G.sampledAction (φ ∘ Ψ) z n t
  let P := G'.sampledAction φ z n t
  have M0 : |O-P|<η/2 := by rw [abs_sub_comm]; exact e0
  change |O-bulk|≤M*V*r^2+η
  have tri : |O-bulk|≤|O-P|+|P-cmp n|+|cmp n-bulk| := by
    calc
      _≤|O-cmp n|+|cmp n-bulk| := abs_sub_le _ _ _
      _≤_ := add_le_add (abs_sub_le O P (cmp n)) le_rfl
  linarith only [tri,M0,e1,D n]

#print axioms actual_fixed_chart_test_replacement_vanishes
#print axioms actual_fixed_chart_weak_comparison
end
end SAQG.Sections.Gravity.ReggeInterpolation
