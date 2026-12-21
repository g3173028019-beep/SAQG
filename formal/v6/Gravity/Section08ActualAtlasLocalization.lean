import Gravity.Section08UniformAtlasHingeTaylor
import Gravity.Section08ActualChartWeakReference
import Gravity.Section08PartitionContinuumRemainder
import Gravity.ReggeAdaptivePhysicalTwoScale

/-! Actual finite-atlas assembly: source density, each chart's
intrinsic edge lengths, the original sample, and the literal
continuum curvature are connected. The theorem explicitly takes
compatible charted registry and metric bounds at each radius;
it does not assert their construction for an arbitrary mesh. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes GeodesicRescaled
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2300000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
variable [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)]
variable [∀ n,Fintype (T n)] [∀ n,Fintype (E n)] [∀ n,DecidableEq (H n)]

def historyCoordinateComponents (G : PhysicalGeodesicHistory R) (t : ℝ) : ComponentField :=
  fun x i j=>G.g (t,x) (axis i) (axis j)

def historyChartStrain (G : PhysicalGeodesicHistory R) (t : ℝ) : Coord→EdgeMetric Coord :=
  fun x=>G.g (t,x)-flatPairContinuous

def actualHingeCurvatureDensity (G : PhysicalGeodesicHistory R) (t : ℝ) (n : ℕ) (h : H n) : ℝ :=
  2*G.hingeArea n h t*G.hingeDefect n h t

def chartLinearHingeReference (G : PhysicalGeodesicHistory R) (t : ℝ) (n : ℕ) (h : H n) : ℝ :=
  2*R.taylorFlatArea n h*(R.registry n).defect (historyChartStrain G t) h

structure ActualNormalAtlasChart
    (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2)
    (r δ Cvol Jb Lbound : ℝ) (S : ℕ)
    (Cg μ A Step RefB Rem Geo AreaB AreaDelta LinB : ℝ) where
  D : ActualDensityPartitionChart (historyCoordinateComponents G t) Cvol r Jb
  R' : PhysicalFiniteRefinement Q T E H
  G' : PhysicalGeodesicHistory R'
  chart : PhysicalRechartedSampleSequence G G' D.Ψ D.A t z D.w
  exactMetric : D.g'=historyCoordinateComponents G' t
  patch : Set Coord
  C : ℝ
  L : ℝ
  M : ℝ
  N : ℝ
  κ : ℝ
  hC : 0≤C
  hL : 0≤L
  hM : 0≤M
  hN : 0≤N
  hκ : 0≤κ
  shape : UniformCausalShape R'
  test : PhysicalRefinementTest R' patch D.w C
  hSmooth : ContDiff ℝ 2 (historyChartStrain G' t)
  lip : metricLipschitzOn (historyChartStrain G' t) patch L
  wSmooth : ContDiff ℝ 2 D.w
  wSupport : HasCompactSupport D.w
  chartGeom : PhysicalAdaptiveTaylorScope R' (historyChartStrain G' t) z M N κ
  U : Set Coord
  U' : Set Coord
  compactU : IsCompact U
  compactU' : IsCompact U'
  sourceScope : ∀ n,R.domain n⊆U
  chartScope : ∀ n,R'.domain n⊆U'
  chartFactor : ∀ n h,(chart.reg n h).B≤Lbound
  star : ∀ n h,((R'.registry n).walk h).length≤S
  primitive : ∀ n h i, let D' := R'.registry n; let X := D'.indexedIncidence h
    actualCircuitWedgeGramMap X (finRotate _) (D'.localHingeScale h) i (R'.taylorFlatLengths n h)
      ∈compactWedgeClass Cg μ
  coeff : ∀ n h i k l, let D' := R'.registry n; let X := D'.indexedIncidence h
    let a := D'.localHingeScale h; let P := physicalAnchor D'.A (D'.ref h)
    ‖a*(X i).after.directionCoeffs (normalizedWedgeFrame P a (X i).ray
      (X (finRotate _ i)).ray k) l‖≤A
  local_size : ∀ᶠ n in atTop,
    PhysicalCircuitSizeInputs G' z n t r δ Step RefB Rem Geo AreaB AreaDelta LinB
  frozen_branch : ∀ᶠ n in atTop,∀ h,
    PhysicalFrozenTaylorAdmissible G' n h t (R'.hingeSample z n h) ∧
    (frozenCovectorMatrix (G'.g (t,R'.hingeSample z n h))).det≠0

omit [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)]
  [∀ n,Fintype (T n)] [∀ n,Fintype (E n)] [∀ n,DecidableEq (H n)] in
theorem ActualNormalAtlasChart.actual_taylor_inputs
    {G : PhysicalGeodesicHistory R} {t : ℝ} {z : ∀ n,H n→Ref 2}
    {r δ Cvol Jb Lbound : ℝ} {S : ℕ}
    {Cg μ A Step RefB Rem Geo AreaB AreaDelta LinB : ℝ}
    (P : ActualNormalAtlasChart G t z r δ Cvol Jb Lbound S Cg μ A Step RefB Rem Geo AreaB AreaDelta LinB) :
    ∀ᶠ n in atTop,PhysicalCircuitTaylorInputs P.G' z n t r δ Step RefB Rem Geo AreaB AreaDelta LinB := by
  have G : (fun x=>P.G'.g (t,x))=fun x=>historyChartStrain P.G' t x+flatPairContinuous := by
    funext x
    unfold historyChartStrain
    abel
  have hD : Differentiable ℝ (fun x=>P.G'.g (t,x)) := by
    rw [G]
    exact (P.hSmooth.differentiable (by norm_num)).add (differentiable_const flatPairContinuous)
  filter_upwards [P.local_size,P.frozen_branch] with n B D
  refine ⟨fun h=>P.G'.taylorFrozen_defect_zero n h t _ (D h).1,B.fit,B.frozen_near,B.length_inc,
    B.metric_tail,B.path_error,fun h=>P.G'.taylorCircuit_affine_zero_at_flat n h t _ (hD _),
    fun h=>P.G'.taylorCircuit_affine_zero_at_actual_frozen n h t _ (hD _) (D h).2 (D h).1,?_,
    B.area_bound,B.area_delta,B.linear_bound⟩
  intro h
  let Z := actualHingePlane P.R' n h
  let x := Z.triangle.tangent (refAxis 0)
  let y := Z.triangle.tangent (refAxis 1)
  have A : Z.triangle.gram.det=flatPair x x*flatPair y y-(flatPair x y)^2 := by
    rw [Matrix.det_fin_two]
    simp only [ProperParam.gram_apply,←flatPair_apply,x,y]
    rw [flatPair_comm (Z.triangle.tangent (refAxis 1)) (Z.triangle.tangent (refAxis 0)),pow_two]
  change flatPair x x*flatPair y y-(flatPair x y)^2≠0
  rw [←A]
  exact ((P.R'.registry n).anchorTriangle_gram_pos h).ne'

omit [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)]
  [∀ n,Fintype (T n)] [∀ n,Fintype (E n)] [∀ n,DecidableEq (H n)] in
theorem actual_chart_linear_bulk_same_cochain
    (G : PhysicalGeodesicHistory R) (t : ℝ) (w : Coord→ℝ) :
    invariantVolumeFactor*(∫ x,classicalFlatScalar inverseBackground
      (fun y i j=>historyChartStrain G t y (axis i) (axis j)) x*w x)=
    ∫ y,w y*backgroundLinearizedDensity (historyCoordinateComponents G t) y := by
  have H : (fun y i j=>historyChartStrain G t y (axis i) (axis j))=
      fun y i j=>historyCoordinateComponents G t y i j-backgroundGram i j := by
    funext y i j
    change G.g (t,y) (axis i) (axis j)-flatPair (axis i) (axis j)=_
    rw [backgroundGram_apply,historyCoordinateComponents,flatPair_apply]
  rw [H,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by unfold backgroundLinearizedDensity; ring

def actual_atlas_localization_at_one_radius
    (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (r δ Cvol Jb Lbound : ℝ) (_hr : 0≤r) (hCvol : 0≤Cvol) (hLbound : 0≤Lbound)
    (S : ℕ) (Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB K : ℝ) (hK : 0≤K)
    (testK : ∀ {R'' : PhysicalFiniteRefinement Q T E H}
      (G'' : PhysicalGeodesicHistory R''),
      (∀ n h,((R''.registry n).walk h).length≤S) →
      (∀ n h i, let D := R''.registry n; let X := D.indexedIncidence h
        actualCircuitWedgeGramMap X (finRotate _) (D.localHingeScale h) i (R''.taylorFlatLengths n h)
          ∈compactWedgeClass Cg μ) →
      (∀ n h i k l, let D := R''.registry n; let X := D.indexedIncidence h
        let a := D.localHingeScale h; let P := physicalAnchor D.A (D.ref h)
        ‖a*(X i).after.directionCoeffs (normalizedWedgeFrame P a (X i).ray
          (X (finRotate _ i)).ray k) l‖≤Ab) →
      ∀ n,PhysicalCircuitTaylorInputs G'' z n t r δ Step RefB Rem Geo AreaB AreaDelta LinB →
        ∀ h, |actualHingeCurvatureDensity G'' t n h-2*R''.taylorFlatArea n h*
          (R''.registry n).defect (G''.taylorPerturbation t (R''.hingeSample z n h)) h|≤
          K*r^2*((R''.registry n).localHingeScale h)^4)
    {I : Type} [Fintype I]
    (atla : I→ActualNormalAtlasChart G t z r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB)
    (ρ : I→Coord→ℝ) (positive : ∀ j x,0≤ρ j x)
    (partition : ∀ n h,∑ j : I,ρ j (R.hingeSample z n h)=1)
    (partition_bulk : ∀ x,φ x≠0→∑ j : I,ρ j x=1)
    (weight_bulk : ∀ j x,(atla j).D.sourceTest x=ρ j x*φ x)
    (weight_sample : ∀ j n h,(atla j).D.w ((atla j).D.Ψ (R.hingeSample z n h))=
      ρ j (R.hingeSample z n h)*φ (R.hingeSample z n h)) :
    AdaptiveRadiusComparison R z φ (actualHingeCurvatureDensity G t) r K Lbound
      (Cvol*Jb*(∫ x,|φ x|)) (∫ x,φ x*actualSmoothCoordinateCurvatureDensity (historyCoordinateComponents G t) x) := by
  let app := fun j=>atla j
  let F := fun j=>chartLinearHingeReference (app j).G' t
  let bulk := fun j=>(app j).D.linearBulk
  let factor := fun _ : I=>Lbound
  have chartJ (j : I) : Tendsto
      (fun n=>∑ h : H n,ρ j (R.hingeSample z n h)*φ (R.hingeSample z n h)*F j n h)
      atTop (𝓝 (bulk j)) := by
    let P := app j
    have X := actual_chart_linear_reference_at_original_sample G P.G' t P.D.Ψ P.D.A P.patch P.D.w z
      P.chart P.U P.U' P.compactU P.compactU' P.sourceScope P.chartScope P.shape P.L P.C P.M P.N P.κ
      Lbound P.hL P.hC P.hM P.hN P.hκ hLbound P.test (historyChartStrain P.G' t) P.hSmooth
      (by intro x u v; change P.G'.g (t,x) u v-flatPair u v=P.G'.g (t,x) v u-flatPair v u
          rw [P.G'.metric_symm,flatPair_comm u v]) P.lip P.wSmooth P.wSupport P.chartGeom P.chartFactor
    have B := actual_chart_linear_bulk_same_cochain P.G' t P.D.w
    rw [←P.exactMetric,←ActualDensityPartitionChart.linearBulk] at B
    rw [B] at X
    have feq : (fun n=>∑ h : H n,ρ j (R.hingeSample z n h)*φ (R.hingeSample z n h)*F j n h)=
        (fun n=>∑ h : H n,P.D.w (P.D.Ψ (R.hingeSample z n h))*
          (2*P.R'.taylorFlatArea n h*(P.R'.registry n).defect (historyChartStrain P.G' t) h)) := by
      funext n
      apply Finset.sum_congr rfl
      intro h _
      rw [show P.D.w (P.D.Ψ (R.hingeSample z n h))=ρ j (R.hingeSample z n h)*φ (R.hingeSample z n h)
        from weight_sample j n h]
      rfl
    rw [feq]
    exact X
  have taylorAll : ∀ᶠ n in atTop,∀ j : I,
      PhysicalCircuitTaylorInputs (app j).G' z n t r δ Step RefB Rem Geo AreaB AreaDelta LinB :=
    Filter.eventually_all.mpr (fun j=>(app j).actual_taylor_inputs)
  refine ⟨I,inferInstance,ρ,factor,F,bulk,fun j n h=>positive j _,partition,fun _=>hLbound,
    fun _=>le_rfl,?_,chartJ,?_⟩
  · filter_upwards [taylorAll] with n hn j h _
    let P := app j
    have J := G.actual_recharted_hingeArea_and_defect P.G' n h t P.D.Ψ P.D.A P.chart.chart
      (P.chart.reg n h) (P.chart.vertex n) P.chart.L P.chart.B P.chart.hL P.chart.hB
      (P.chart.speed n) (P.chart.orient n h) (P.chart.strict n h)
    have Q := testK P.G' P.star P.primitive P.coeff n (hn j) h
    have E : (P.R'.registry n).defect (P.G'.taylorPerturbation t (P.R'.hingeSample z n h)) h=
        (P.R'.registry n).defect (historyChartStrain P.G' t) h := by
      have eq : (fun x=>P.G'.g (t,x))=fun x=>historyChartStrain P.G' t x+flatPairContinuous := by
        funext x
        unfold historyChartStrain
        abel
      have C : Continuous (fun x=>P.G'.g (t,x)) := by
        rw [eq]
        exact ((P.hSmooth.differentiable (by norm_num)).add
          (differentiable_const flatPairContinuous)).continuous
      unfold PhysicalGeodesicHistory.taylorPerturbation historyChartStrain
      rw [(P.R'.registry n).defect_subtract_constant_metric _ C _ h,
        (P.R'.registry n).defect_subtract_constant_metric _ C _ h]
    rw [E] at Q
    change |actualHingeCurvatureDensity G t n h-chartLinearHingeReference P.G' t n h|≤_
    have A : actualHingeCurvatureDensity G t n h=actualHingeCurvatureDensity P.G' t n h := by
      unfold actualHingeCurvatureDensity
      rw [J.1,J.2]
    rw [A]
    have U := (P.chart.reg n h).actual_registered_local_scale
    rw [U] at Q
    exact Q.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (P.chart.reg n h).posB.le ((R.registry n).localHingeScale_pos h).le)
      (mul_le_mul_of_nonneg_right (P.chartFactor n h) ((R.registry n).localHingeScale_pos h).le) _)
      (mul_nonneg hK (sq_nonneg r)))
  · have B := actual_atlas_curvature_density_partition_remainder
      (historyCoordinateComponents G t) φ Cvol r Jb hCvol (fun j=>(app j).D) ρ positive weight_bulk partition_bulk
    exact B.trans_eq (by ring)

structure ActualNormalAtlasRadiusWitness
    (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (r δ Cvol Jb Lbound : ℝ) (S : ℕ)
    (Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB : ℝ) where
  J : Type
  finiteJ : Fintype J
  charts : J→ActualNormalAtlasChart G t z r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB
  weight : J→Coord→ℝ
  positive : ∀ j x,0≤weight j x
  partition_hinges : letI := finiteJ; ∀ n h,∑ j : J,weight j (R.hingeSample z n h)=1
  partition_bulk : letI := finiteJ; ∀ x,φ x≠0→∑ j : J,weight j x=1
  weight_bulk : ∀ j x,(charts j).D.sourceTest x=weight j x*φ x
  weight_sample : ∀ j n h,(charts j).D.w ((charts j).D.Ψ (R.hingeSample z n h))=
    weight j (R.hingeSample z n h)*φ (R.hingeSample z n h)

/-- The original nonlinear weak limit on a realized controlled atlas.
The input is the atlas with genuine geometry and local quantitative
bounds, not an assumed local Taylor/weak/density comparison. -/
theorem actual_original_tested_action_weak_limit_from_controlled_atlas
    (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (C F Cvol Jb Lbound r₀ : ℝ) (hC : 0≤C) (hF : 0≤F)
    (hCvol : 0≤Cvol) (hJb : 0≤Jb) (hLbound : 0≤Lbound) (hr₀ : 0<r₀)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (S : ℕ) (Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB : ℝ)
    (hμ : 0<μ) (hAb : 0≤Ab) (hStep : 0≤Step) (hRef : 0≤RefB)
    (hRem : 0≤Rem) (hGeo : 0≤Geo) (hArea : 0≤AreaB) (hDel : 0≤AreaDelta) (hLin : 0≤LinB)
    (atlas : ∀ δ>0,∀ r>0,r≤r₀ →
      Nonempty (ActualNormalAtlasRadiusWitness G t z φ r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB)) :
    Tendsto (fun n=>G.sampledAction φ z n t) atTop
      (𝓝 (∫ x,φ x*actualSmoothCoordinateCurvatureDensity (historyCoordinateComponents G t) x)) := by
  obtain ⟨δ,hδ,K,hK,W⟩ := actual_pointwise_hinge_Taylor_uniform_before_charts S Cg μ Ab 1
    Step RefB Rem Geo AreaB AreaDelta LinB hμ hAb zero_le_one hStep hRef hRem hGeo hArea hDel hLin
  let bulk := ∫ x,φ x*actualSmoothCoordinateCurvatureDensity (historyCoordinateComponents G t) x
  let Ccont := Cvol*Jb*(∫ x,|φ x|)
  have hCcont : 0≤Ccont := by
    unfold Ccont
    exact mul_nonneg (mul_nonneg hCvol hJb) (integral_nonneg fun x=>abs_nonneg _)
  have eqAction : (fun n=>G.sampledAction φ z n t)=R.testedDensity z φ (actualHingeCurvatureDensity G t) := by
    funext n
    unfold PhysicalGeodesicHistory.sampledAction PhysicalFiniteRefinement.testedDensity
    apply Finset.sum_congr rfl
    intro h _
    unfold actualHingeCurvatureDensity
    ring
  rw [eqAction]
  apply physical_adaptive_partition_two_scale R z φ (actualHingeCurvatureDensity G t)
    C K F Lbound Ccont bulk r₀ hC hK hF hLbound hCcont hr₀ shape testBound U hU scope
  intro r hr bound
  obtain ⟨P⟩ := atlas δ hδ r hr bound
  let fin : Fintype P.J := P.finiteJ
  refine ⟨actual_atlas_localization_at_one_radius G t z φ r δ Cvol Jb Lbound hr.le hCvol hLbound
    S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB K hK ?_ P.charts P.weight P.positive
    P.partition_hinges P.partition_bulk P.weight_bulk P.weight_sample⟩
  intro R'' G'' star prim coef n jet h
  have B := W G'' z (fun _=>1) t star (by intro n h; norm_num) prim coef r hr.le n jet h
  simpa only [actualHingeCurvatureDensity,mul_one] using B

#print axioms ActualNormalAtlasChart.actual_taylor_inputs
#print axioms actual_atlas_localization_at_one_radius
#print axioms actual_original_tested_action_weak_limit_from_controlled_atlas
end
end SAQG.Sections.Gravity.ReggeInterpolation
