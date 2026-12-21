import Gravity.Section08ActualPartialSampledWeak
import Gravity.Section08RestrictedAtlasActualVariations

/-! The two-scale original action comparison needs no global target
history or full registry in any chart. At each radius it uses the
literally recharted retained cells and active closed stars from the
original history, with explicit per-star physical controls. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 4300000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

private theorem actual_charted_strain_compact_bulk (g : Coord→EdgeMetric Coord) (w : Coord→ℝ) :
    invariantVolumeFactor*(∫ x,classicalFlatScalar inverseBackground
      (fun y i j=>(g y-flatPairContinuous) (axis i) (axis j)) x*w x)=
    ∫ x,w x*backgroundLinearizedDensity (fun y i j=>g y (axis i) (axis j)) x := by
  have E : (fun y i j=>(g y-flatPairContinuous) (axis i) (axis j))=
      fun y i j=>g y (axis i) (axis j)-backgroundGram i j := by
    funext y i j
    change g y (axis i) (axis j)-flatPair (axis i) (axis j)=_
    rw [backgroundGram_apply,flatPair_apply]
  rw [E,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by unfold backgroundLinearizedDensity; ring

theorem ActualOrientedLocalMesh.actual_partial_constant_cancels
    {n : ℕ} {K : Q n→Prop} {Ψ : Coord→Coord} (P : ActualOrientedLocalMesh R n K Ψ)
    (h : {h : H n // OriginalFullStarRetained R n K h}) (g : Coord→EdgeMetric Coord) (cg : Continuous g)
    (k : EdgeMetric Coord) :
    P.activeChartDefect 1 (fun y=>g y-k) h=P.activeChartDefect 1 g h := by
  let X := P.rechartedIncidence h.1 h.2
  let next := finRotate ((R.registry n).walk h.1).length
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hB : ∀ (x u v : Coord),(0:FlatDevelopedJet.LinearStrain) x u v=(0:FlatDevelopedJet.LinearStrain) x v u := by simp
  have zero := indexed_transition_zero_of_vertex_strain X next (actualAffineStrain k 0 0)
    (actualAffineVertexMove k 0 0) (ActualOrientedLocalMesh.original_active_star_closed R n P h.1 h.2 one)
    (fun S=>actual_affine_is_vertex_strain S k 0 0 hB)
  have eq : actualAffineStrain k 0 0=(fun _=>k) := by funext x; simp [actualAffineStrain]; exact add_zero k
  rw [eq] at zero
  change -(∑ i,(X i).transition (fun y=>g y-k))=-(∑ i,(X i).transition g)
  simp_rw [PlaneIncidence.transition_sub _ _ (fun _=>k) cg continuous_const,Finset.sum_sub_distrib,zero,sub_zero]

structure ActualPartialPhysicalConstants where
  star : ℕ
  Cg : ℝ
  μ : ℝ
  Ab : ℝ
  Step : ℝ
  RefB : ℝ
  Rem : ℝ
  Geo : ℝ
  AreaB : ℝ
  AreaDelta : ℝ
  LinB : ℝ
  μpos : 0<μ
  Ab0 : 0≤Ab
  Step0 : 0≤Step
  RefB0 : 0≤RefB
  Rem0 : 0≤Rem
  Geo0 : 0≤Geo
  AreaB0 : 0≤AreaB
  AreaDelta0 : 0≤AreaDelta
  LinB0 : 0≤LinB

structure ActualPartialStarPhysicalData
    {n : ℕ} {K : Q n→Prop} {Ψ : Coord→Coord} (P : ActualOrientedLocalMesh R n K Ψ)
    (G : PhysicalGeodesicHistory R) (t : ℝ)
    (h₀ : {h : H n // OriginalFullStarRetained R n K h})
    (g : Coord→EdgeMetric Coord) (x : Coord) (a r δ : ℝ) (B : ActualPartialPhysicalConstants) where
  aPos : 0<a
  star : ((R.registry n).walk h₀.1).length≤B.star
  strict : ∀ i,(actualHingePlane R n h₀.1).edgeTangentDet ((R.registry n).indexedIncidence h₀.1 i).after
    (G.squaredEdges n (R.incidentCell n h₀.1 i) t)≠0
  sign : ∀ i,
    let X := (R.registry n).indexedIncidence h₀.1
    if G.pos n h₀.1 i then 0<SignedGramAngle.orientedArea (X i).ray (X (finRotate _ i)).ray
    else SignedGramAngle.orientedArea (X i).ray (X (finRotate _ i)).ray<0
  primitive : ∀ i,
    let X := P.rechartedIncidence h₀.1 h₀.2
    actualCircuitWedgeGramMap X (finRotate _) a i (flatNormalizedCircuitData X a)∈compactWedgeClass B.Cg B.μ
  coefficient : ∀ i k l,
    let X := P.rechartedIncidence h₀.1 h₀.2
    ‖a*(X i).after.directionCoeffs (normalizedWedgeFrame (P.rechartedPlane h₀.1 h₀.2) a
      (X i).ray (X (finRotate _ i)).ray k) l‖≤B.Ab
  tangentDet : (P.rechartedPlane h₀.1 h₀.2).triangle.gram.det≠0
  frozen : let X := P.rechartedIncidence h₀.1 h₀.2; ActualLocalFrozenCircuit X (finRotate _) a (g x)
  affine : FlatDevelopedJet.LinearStrain
  affineSym : ∀ y u v,affine y u v=affine y v u
  ball : B.RefB*r^2+B.Step*a*r≤δ
  baseNear : let X := P.rechartedIncidence h₀.1 h₀.2;
    ‖normalizedConstantMetricData X a (g x)-flatNormalizedCircuitData X a‖≤B.RefB*r^2
  increment : let X := P.rechartedIncidence h₀.1 h₀.2;
    ‖originalRetainedNormalizedEnergy G n h₀.1 t a-normalizedConstantMetricData X a (g x)‖≤B.Step*a*r
  tail : let X := P.rechartedIncidence h₀.1 h₀.2;
    ‖normalizedPhysicalMomentDirection X a (fun y=>g y-g x)-
      normalizedPhysicalMomentDirection X a (actualAffineStrain 0 affine x)‖≤B.Rem*a^2
  realPath : ∀ i j k,
    |G.squaredEdges n (R.incidentCell n h₀.1 i) t j k-
      physicalMoment (P.rechartedIncidence h₀.1 h₀.2 i).after g j k|≤B.Geo*a^4*r^2
  area : |G.hingeArea n h₀.1 t|≤B.AreaB*a^2
  areaD : |G.hingeArea n h₀.1 t-(P.rechartedPlane h₀.1 h₀.2).triangle.properArea|≤B.AreaDelta*a^2*r^2
  linear : |P.activeChartDefect 1 (fun y=>g y-g x) h₀|≤B.LinB*a^2

theorem actual_partial_chart_uniform_original_physical_remainder
    (B : ActualPartialPhysicalConstants) :
    ∃ δ>0,∃ C≥0,∀ {n : ℕ} {K : Q n→Prop} {Ψ : Coord→Coord}
      (P : ActualOrientedLocalMesh R n K Ψ) (G : PhysicalGeodesicHistory R) (t r a : ℝ),0≤r→
      ∀ (h : {h : H n // OriginalFullStarRetained R n K h}) (g : Coord→EdgeMetric Coord)
      (x : Coord),Continuous g→ActualPartialStarPhysicalData P G t h g x a r δ B→
      |actualHingeCurvatureDensity G t n h.1-
        P.actualChartLinearReference (fun y=>g y-flatPairContinuous) h|≤C*r^2*a^4 := by
  -- The two constants are chosen before every star, level, or chart.
  obtain ⟨δ,hδ,C,hC,W⟩ := actual_active_star_original_remainder_from_literal_controls
    B.star B.Cg B.μ B.Ab B.Step B.RefB B.Rem B.Geo B.AreaB B.AreaDelta B.LinB
    B.μpos B.Ab0 B.Step0 B.RefB0 B.Rem0 B.Geo0 B.AreaB0 B.AreaDelta0 B.LinB0
  refine ⟨δ,hδ,C,hC,?_⟩
  intro n K Ψ P G t r a hr h g x cg D
  let X := P.rechartedIncidence h.1 h.2
  let rot := finRotate ((R.registry n).walk h.1).length
  let pos := G.pos n h.1
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have ns (i : Fin (((R.registry n).walk h.1).length)) : if pos i then 0<SignedGramAngle.orientedArea (X i).ray (X (rot i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (rot i)).ray<0 := by
    have si := D.sign i
    change (if pos i then _ else _) at si
    have ne : SignedGramAngle.orientedArea ((R.registry n).indexedIncidence h.1 i).ray
        ((R.registry n).indexedIncidence h.1 (rot i)).ray≠0 := by
      cases e : pos i
      · simp only [e,Bool.false_eq_true,ite_false] at si; exact si.ne
      · simp only [e,ite_true] at si; exact si.ne'
    have Q := P.original_oriented_wedge_on_original_branch h.1 h.2 i ne one
    cases e : pos i
    · simp only [e,Bool.false_eq_true,ite_false] at si ⊢; exact Q.2.mpr si
    · simp only [e,ite_true] at si ⊢; exact Q.1.mpr si
  have hp := original_actual_retained_normalized_path_difference P G h.1 h.2 t a r B.Geo D.aPos B.Geo0 g cg x D.realPath
  have E := W X rot pos a r D.aPos hr (by simpa using D.star) D.primitive D.coefficient
    (ActualOrientedLocalMesh.original_active_star_closed R n P h.1 h.2 one) ns D.tangentDet
    (g x) D.frozen D.affine x D.affineSym (fun y=>g y-g x) (originalRetainedNormalizedEnergy G n h.1 t a)
    (G.hingeArea n h.1 t) (P.rechartedPlane h.1 h.2).triangle.properArea D.ball D.baseNear D.increment D.tail hp D.area D.areaD D.linear
  rw [original_actual_retained_normalized_defect P G h.1 h.2 t a D.aPos.ne' D.strict] at E
  change |actualHingeCurvatureDensity G t n h.1-
    P.actualChartLinearReference (fun y=>g y-flatPairContinuous) h|≤_
  have eq : P.actualChartLinearReference (fun y=>g y-flatPairContinuous) h=
      2*(P.rechartedPlane h.1 h.2).triangle.properArea*(-∑ i,(X i).transition (fun y=>g y-g x)) := by
    unfold ActualOrientedLocalMesh.actualChartLinearReference
    rw [P.actual_partial_constant_cancels h g cg flatPairContinuous,←P.actual_partial_constant_cancels h g cg (g x)]
    rfl
  rw [eq]
  exact E

structure ActualPartialPhysicalAtlasChart (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2)
    (a : ℕ→ℝ) (r δ Cvol Jb Lbound : ℝ) (B : ActualPartialPhysicalConstants) where
  density : ActualDensityPartitionChart (historyCoordinateComponents G t) Cvol r Jb
  metric : Coord→EdgeMetric Coord
  exact : density.g'=fun y i j=>metric y (axis i) (axis j)
  metricContinuous : Continuous metric
  keep : ∀ n,Q n→Prop
  mesh : ∀ n,ActualOrientedLocalMesh R n (keep n) density.Ψ
  linear : ActualPartialLinearChartData R keep density.Ψ mesh (fun y=>metric y-flatPairContinuous)
    density.w density.sourceTest z a
  scale : ∀ n,H n→ℝ
  scaleBound : ∀ n h,scale n h≤Lbound*(R.registry n).localHingeScale h
  active : ∀ n h,density.sourceTest (R.hingeSample z n h)≠0→OriginalFullStarRetained R n (keep n) h
  physical : ∀ᶠ n in atTop,∀ h : {h : H n // OriginalFullStarRetained R n (keep n) h},
    density.sourceTest (R.hingeSample z n h.1)≠0→
    Nonempty (ActualPartialStarPhysicalData (mesh n) G t h metric (density.Ψ (R.hingeSample z n h.1))
      (scale n h.1) r δ B)

structure ActualPartialPhysicalRadiusWitness (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2)
    (φ : Coord→ℝ) (a : ℕ→ℝ) (r δ Cvol Jb Lbound : ℝ) (B : ActualPartialPhysicalConstants) where
  J : Type
  finiteJ : Fintype J
  charts : J→ActualPartialPhysicalAtlasChart G t z a r δ Cvol Jb Lbound B
  weight : J→Coord→ℝ
  positive : ∀ j x,0≤weight j x
  partition : letI := finiteJ; ∀ x,φ x≠0→∑ j : J,weight j x=1
  weight_bulk : ∀ j x,(charts j).density.sourceTest x=weight j x*φ x

variable [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (T n)] [∀ n,Fintype (E n)]
  [∀ n,Fintype (H n)] [∀ n,DecidableEq (H n)]

theorem ActualPartialPhysicalAtlasChart.actual_original_sampled_weak
    {G : PhysicalGeodesicHistory R} {t : ℝ} {z : ∀ n,H n→Ref 2}
    {a : ℕ→ℝ} {r δ Cvol Jb Lbound : ℝ} {B : ActualPartialPhysicalConstants}
    (P : ActualPartialPhysicalAtlasChart G t z a r δ Cvol Jb Lbound B)
    (a0 : ∀ n,0≤a n) (aV : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n=>∑ h : H n,P.density.sourceTest (R.hingeSample z n h)*
      (P.mesh n).actualChartLinearReferenceOnOriginal (fun y=>P.metric y-flatPairContinuous) h)
      atTop (𝓝 P.density.linearBulk) := by
  classical
  let q : ∀ n,Fintype {q : Q n // P.keep n q} := fun _=>Fintype.ofFinite _
  let d : ∀ n,DecidableEq {q : Q n // P.keep n q} := fun _=>Classical.decEq _
  let f : ∀ n,Fintype ((R.face n).RetainedPair (P.keep n)) := fun n=>by
    unfold MeshFaceIncidences.RetainedPair
    exact Fintype.ofFinite _
  let e : ∀ n,Fintype ((R.face n).RetainedExposed (P.keep n)) := fun n=>by
    unfold MeshFaceIncidences.RetainedExposed
    exact Fintype.ofFinite _
  let h : ∀ n,Fintype {h : H n // OriginalFullStarRetained R n (P.keep n) h} := fun _=>Fintype.ofFinite _
  have W := original_actual_partial_sampled_weak_limit P.keep P.density.Ψ P.mesh
    (fun y=>P.metric y-flatPairContinuous) P.density.w P.density.sourceTest z a a0 aV P.linear
  rw [actual_charted_strain_compact_bulk,←P.exact] at W
  exact W

theorem original_actual_physical_weak_limit_on_partial_atlas
    (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (C F Cvol Jb Lbound r₀ : ℝ) (hC : 0≤C) (hF : 0≤F) (hCvol : 0≤Cvol)
    (hJb : 0≤Jb) (hLbound : 0≤Lbound) (hr₀ : 0<r₀)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a : ℕ→ℝ) (a0 : ∀ n,0≤a n) (aV : Tendsto a atTop (𝓝 0))
    (B : ActualPartialPhysicalConstants)
    (atlas : ∀ δ>0,∀ r>0,r≤r₀→Nonempty (ActualPartialPhysicalRadiusWitness G t z φ a r δ Cvol Jb Lbound B)) :
    Tendsto (fun n=>G.sampledAction φ z n t) atTop (𝓝 (actualTestedContinuumAction G φ t)) := by
  obtain ⟨δ,hδ,A,hA,W⟩ := actual_partial_chart_uniform_original_physical_remainder (R:=R) B
  let Ccont := Cvol*Jb*(∫ x,|φ x|)
  have hCcont : 0≤Ccont := by unfold Ccont; exact mul_nonneg (mul_nonneg hCvol hJb) (integral_nonneg fun x=>abs_nonneg _)
  have E : (fun n=>G.sampledAction φ z n t)=R.testedDensity z φ (actualHingeCurvatureDensity G t) := by
    funext n
    unfold PhysicalGeodesicHistory.sampledAction PhysicalFiniteRefinement.testedDensity
    apply Finset.sum_congr rfl
    intro h _
    unfold actualHingeCurvatureDensity
    ring
  rw [E]
  apply physical_adaptive_partition_two_scale R z φ (actualHingeCurvatureDensity G t)
    C A F Lbound Ccont (actualTestedContinuumAction G φ t) r₀ hC hA hF hLbound hCcont hr₀ shape testBound U hU scope
  intro r hr small
  obtain ⟨P⟩ := atlas δ hδ r hr small
  let f : Fintype P.J := P.finiteJ
  let ref := fun j n h=>(P.charts j).mesh n |>.actualChartLinearReferenceOnOriginal (fun y=>(P.charts j).metric y-flatPairContinuous) h
  have weak (j : P.J) := (P.charts j).actual_original_sampled_weak a0 aV
  have err (j : P.J) : ∀ᶠ n in atTop,∀ h,
      P.weight j (R.hingeSample z n h)*φ (R.hingeSample z n h)≠0→
      |actualHingeCurvatureDensity G t n h-ref j n h|≤A*r^2*(Lbound*(R.registry n).localHingeScale h)^4 := by
    let X := P.charts j
    filter_upwards [X.physical] with n hPhysical h active
    have ah : X.density.sourceTest (R.hingeSample z n h)≠0 := by rw [P.weight_bulk]; exact active
    let h' := (⟨h,X.active n h ah⟩ : {h : H n // OriginalFullStarRetained R n (X.keep n) h})
    obtain ⟨D⟩ := hPhysical h' ah
    have Q := W (X.mesh n) G t r (X.scale n h) hr.le h' X.metric (X.density.Ψ (R.hingeSample z n h)) X.metricContinuous D
    have eq : ref j n h=(X.mesh n).actualChartLinearReference (fun y=>X.metric y-flatPairContinuous) h' :=
      (X.mesh n).actualChartLinearReferenceOnOriginal_of_active _ h'
    rw [eq]
    exact Q.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.aPos.le (X.scaleBound n h) 4) (by positivity))
  have hCErr := actual_atlas_curvature_density_partition_remainder (historyCoordinateComponents G t)
    φ Cvol r Jb hCvol (fun j=>(P.charts j).density) P.weight P.positive P.weight_bulk P.partition
  refine ⟨actual_radius_comparison_from_effective_local_partition R z φ (actualHingeCurvatureDensity G t) r A Lbound
    Ccont (actualTestedContinuumAction G φ t) hA hLbound P.weight ref
    (fun j=>(P.charts j).density.linearBulk) P.positive P.partition (Filter.eventually_all.mpr err) ?_ ?_⟩
  · intro j
    simpa only [P.weight_bulk,ref] using weak j
  · exact hCErr.trans_eq (by unfold Ccont; ring)

#print axioms ActualOrientedLocalMesh.actual_partial_constant_cancels
#print axioms actual_partial_chart_uniform_original_physical_remainder
#print axioms ActualPartialPhysicalAtlasChart.actual_original_sampled_weak
#print axioms original_actual_physical_weak_limit_on_partial_atlas
end
end SAQG.Sections.Gravity.ReggeInterpolation
