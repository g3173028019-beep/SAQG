import Gravity.Section08ActualPartialAtlasTail
import Gravity.Section08ActualPartialAtlasVariations

/-! Actual chart geometry and test coverage are only asserted on their
own sufficient refinement tail. The true physical original action and
both derivatives use no common time- or radius-independent coarse mesh
fit beyond the smooth source's uniform derivative inputs. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 4100000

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

structure ActualPartialEventualAtlasChart (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2)
    (a : ℕ→ℝ) (r δ Cvol Jb Lbound : ℝ) (B : ActualPartialPhysicalConstants) where
  density : ActualDensityPartitionChart (historyCoordinateComponents G t) Cvol r Jb
  metric : Coord→EdgeMetric Coord
  exact : density.g'=fun y i j=>metric y (axis i) (axis j)
  metricContinuous : Continuous metric
  keep : ∀ n,Q n→Prop
  mesh : ∀ n,ActualOrientedLocalMesh R n (keep n) density.Ψ
  start : ℕ
  linear : ActualPartialLinearChartData (R.actualTail start) (fun n=>keep (n+start)) density.Ψ
    (fun n=>(mesh (n+start)).actualTail R start n) (fun y=>metric y-flatPairContinuous)
    density.w density.sourceTest (fun n=>z (n+start)) (fun n=>a (n+start))
  scale : ∀ n,H n→ℝ
  scaleBound : ∀ n h,scale n h≤Lbound*(R.registry n).localHingeScale h
  active : ∀ᶠ n in atTop,∀ h,density.sourceTest (R.hingeSample z n h)≠0→OriginalFullStarRetained R n (keep n) h
  physical : ∀ᶠ n in atTop,∀ h : {h : H n // OriginalFullStarRetained R n (keep n) h},
    density.sourceTest (R.hingeSample z n h.1)≠0→
    Nonempty (ActualPartialStarPhysicalData (mesh n) G t h metric (density.Ψ (R.hingeSample z n h.1))
      (scale n h.1) r δ B)

structure ActualPartialEventualRadiusWitness (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2)
    (φ : Coord→ℝ) (a : ℕ→ℝ) (r δ Cvol Jb Lbound : ℝ) (B : ActualPartialPhysicalConstants) where
  J : Type
  finiteJ : Fintype J
  charts : J→ActualPartialEventualAtlasChart G t z a r δ Cvol Jb Lbound B
  weight : J→Coord→ℝ
  positive : ∀ j x,0≤weight j x
  partition : letI := finiteJ; ∀ x,φ x≠0→∑ j : J,weight j x=1
  weight_bulk : ∀ j x,(charts j).density.sourceTest x=weight j x*φ x

variable [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (T n)] [∀ n,Fintype (E n)]
  [∀ n,Fintype (H n)] [∀ n,DecidableEq (H n)]

theorem ActualPartialEventualAtlasChart.actual_original_sampled_weak
    {G : PhysicalGeodesicHistory R} {t : ℝ} {z : ∀ n,H n→Ref 2}
    {a : ℕ→ℝ} {r δ Cvol Jb Lbound : ℝ} {B : ActualPartialPhysicalConstants}
    (P : ActualPartialEventualAtlasChart G t z a r δ Cvol Jb Lbound B)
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
  have W := original_actual_partial_sampled_weak_limit_after_finite_tail R P.keep P.density.Ψ P.mesh
    (fun y=>P.metric y-flatPairContinuous) P.density.w P.density.sourceTest z a a0 aV P.start P.linear
  rw [actual_charted_strain_compact_bulk,←P.exact] at W
  exact W

theorem original_actual_physical_weak_limit_on_eventual_partial_atlas
    (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (C F Cvol Jb Lbound r₀ : ℝ) (hC : 0≤C) (hF : 0≤F) (hCvol : 0≤Cvol)
    (hJb : 0≤Jb) (hLbound : 0≤Lbound) (hr₀ : 0<r₀)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a : ℕ→ℝ) (a0 : ∀ n,0≤a n) (aV : Tendsto a atTop (𝓝 0))
    (B : ActualPartialPhysicalConstants)
    (atlas : ∀ δ>0,∀ r>0,r≤r₀→Nonempty (ActualPartialEventualRadiusWitness G t z φ a r δ Cvol Jb Lbound B)) :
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
    filter_upwards [X.physical,X.active] with n hPhysical hActive h active
    have ah : X.density.sourceTest (R.hingeSample z n h)≠0 := by rw [P.weight_bulk]; exact active
    let h' := (⟨h,hActive h ah⟩ : {h : H n // OriginalFullStarRetained R n (X.keep n) h})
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

theorem original_actual_eventual_partial_atlas_both_variations_from_smooth_bulk
    (G : PhysicalGeodesicHistory R) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (τ C F Cvol Jb Lbound r₀ : ℝ) (hτ : 0<τ) (hC : 0≤C) (hF : 0≤F)
    (hCvol : 0≤Cvol) (hJb : 0≤Jb) (hLbound : 0≤Lbound) (hr₀ : 0<r₀)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (B : ActualPartialPhysicalConstants)
    (a : ℕ→ℝ) (ha : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0)) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (atlas : ∀ t,|t|≤τ→∀ δ>0,∀ r>0,r≤r₀ →
      Nonempty (ActualPartialEventualRadiusWitness G t z φ a r δ Cvol Jb Lbound B))
    (scale : ∀ n q i j,ContDiff ℝ 3 (G.edge n q i j).scale)
    (dir : ∀ n q i j,ContDiff ℝ 3 (G.edge n q i j).direction)
    (metric : ContDiff ℝ 5 G.g) (connection : ContDiff ℝ 3 G.Γ)
    (strictArea : ∀ n h t,|t|≤τ→0<RegisteredHingeArea.gramDet (G.hingeSquaredSides n h t))
    (strictAngle : ∀ n h t,|t|≤τ→∀ i,
      let D := R.registry n; let A := physicalAnchor D.A (D.ref h)
      let X := D.indexedIncidence h
      G.squaredEdges n (R.incidentCell n h i) t∈A.strictEdgeWedge (X i).after (X i).ray (X (finRotate _ i)).ray)
    (exactArea : ∃ A≥0,∀ n h t,|t|≤τ→∀ j≤(3:ℕ),
        |iteratedDeriv j (G.hingeNormalizedArea n h) t|≤A)
    (exactAngle : ∃ B≥0,∀ n h t,|t|≤τ→∀ j≤(3:ℕ),
        |iteratedDeriv j (G.hingeDefect n h) t|≤B*((R.registry n).localHingeScale h)^2)
    (T₀ : ℝ) (smaller : τ<T₀) (hφ : ContDiff ℝ 3 φ) (compact : HasCompactSupport φ)
    (det : ∀ t∈Ioo (-T₀) T₀,∀ x∈tsupport φ,Matrix.det (historyCoordinateComponents G t x : Matrix4)<0) :
    (∀ t,|t|≤τ→Tendsto (fun n=>G.sampledAction φ z n t) atTop (𝓝 (actualTestedContinuumAction G φ t))) ∧
    Tendsto (fun n=>iteratedDeriv 1 (G.sampledAction φ z n) 0)
      atTop (𝓝 (iteratedDeriv 1 (actualTestedContinuumAction G φ) 0)) ∧
    Tendsto (fun n=>iteratedDeriv 2 (G.sampledAction φ z n) 0)
      atTop (𝓝 (iteratedDeriv 2 (actualTestedContinuumAction G φ) 0)) := by
  have weak (t : ℝ) (ht : |t|≤τ) : Tendsto (fun n=>G.sampledAction φ z n t)
      atTop (𝓝 (actualTestedContinuumAction G φ t)) :=
    original_actual_physical_weak_limit_on_eventual_partial_atlas G t z φ C F Cvol Jb Lbound r₀
      hC hF hCvol hJb hLbound hr₀ shape testBound U hU scope a ha vanish B (atlas t ht)
  obtain ⟨B,hB,m⟩ := original_physical_geodesic_adaptive_uniform_action_third G φ z τ C F hC hF
    a ha hs shape U hU scope testBound scale dir (metric.of_le (by norm_num)) connection strictArea strictAngle exactArea exactAngle
  obtain ⟨D,hD,bulk⟩ := original_actual_continuum_action_compact_third_bound G φ hφ compact τ T₀ smaller metric det
  exact ⟨weak,original_weak_history_local_first_and_second (G.sampledAction φ z)
    (actualTestedContinuumAction G φ) τ B D hτ hB hD weak m bulk⟩

#print axioms ActualPartialEventualAtlasChart.actual_original_sampled_weak
#print axioms original_actual_physical_weak_limit_on_eventual_partial_atlas
#print axioms original_actual_eventual_partial_atlas_both_variations_from_smooth_bulk
end
end SAQG.Sections.Gravity.ReggeInterpolation
