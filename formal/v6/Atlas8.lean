import Gravity.Section08ActualNormalizedGlobalVariations

/-! §8. Repair the radius choice without changing the original physical action, the
two derivatives, the mesh, the normalized fields or the star estimates.
The compact Taylor tube is selected once before restricting the chart radius.
Adapted from Section08ActualPartialAtlasEventually and
Section08ActualNormalizedGlobalVariations (SAQG_02-12_45f0de4). -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped Topology ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 750

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
/-- A positive fixed radius cannot fit arbitrary Taylor tolerances on
a persistently tested physical star if the reference constant is positive. -/
theorem registered_fixed_radius_forces_zero_reference
    {G : PhysicalGeodesicHistory R} {t : ℝ} {z : ∀ n,H n→Ref 2} {a : ℕ→ℝ}
    {r b : ℝ} {B : ActualPartialPhysicalConstants}
    {c : Coord} {Ξ : Coord→Coord} {g : Coord→EdgeMetric Coord} {u w : Coord→ℝ}
    (rp : 0<r)
    (seen : ∃ᶠ n in atTop,∃ h : H n,u (R.hingeSample z n h)≠0)
    (all : ∀ δ>0,Nonempty (ActualRegisteredLocalComparison G t z a r δ b B c Ξ g u w)) :
    B.RefB=0 := by
  have nonneg := B.RefB0
  by_contra nz
  have hB : 0<B.RefB := lt_of_le_of_ne nonneg (Ne.symm nz)
  have h : 0<B.RefB*r^2 := by positivity
  obtain ⟨P⟩ := all _ (half_pos h)
  obtain ⟨n,⟨j,hj⟩,act,phys⟩ := (seen.and_eventually (P.active.and P.physical)).exists
  obtain ⟨X⟩ := phys ⟨j,act j hj⟩ hj
  have hn := mul_nonneg (mul_nonneg B.Step0 X.aPos.le) rp.le
  exact (not_le_of_gt (half_lt_self h)) ((le_add_of_nonneg_right hn).trans X.ball)

/-- The global result needs only this order of scales, with a single
set of physical constants independent of the test radius and tolerance. -/
def FittedLocalComparison
    (G : PhysicalGeodesicHistory R) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (a : ℕ→ℝ) (τ tol : ℝ) : Prop :=
  ∀ t,|t|≤τ→∀ m>0,
      ∃ b≥0,∃ B : ActualPartialPhysicalConstants,∀ δ>0,∃ r₀>0,
      ∀ D≥0,∀ r>0,r≤r₀→∀ P : ActualRegisteredNormalizedFinitePartition G t φ m D r tol,
      ∀ j,Nonempty (ActualRegisteredLocalComparison G t z a r δ b B (P.center j) (P.localField j).Ξ
        (G.normalizedMasterMetric t (P.center j) (P.J j)) (fun x=>P.weight j x*φ x) (P.w j))

variable [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (T n)] [∀ n,Fintype (E n)]
  [∀ n,Fintype (H n)] [∀ n,DecidableEq (H n)]

theorem original_actual_physical_weak_limit_on_fitted_partial_atlas
    (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (C F Cvol Jb Lbound : ℝ) (hC : 0≤C) (hF : 0≤F) (hCvol : 0≤Cvol)
    (hJb : 0≤Jb) (hLbound : 0≤Lbound)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a : ℕ→ℝ) (a0 : ∀ n,0≤a n) (aV : Tendsto a atTop (𝓝 0))
    (B : ActualPartialPhysicalConstants)
    (atlas : ∀ δ>0,∃ r₀>0,∀ r>0,r≤r₀→Nonempty (ActualPartialEventualRadiusWitness G t z φ a r δ Cvol Jb Lbound B)) :
    Tendsto (fun n=>G.sampledAction φ z n t) atTop (𝓝 (actualTestedContinuumAction G φ t)) := by
  obtain ⟨δ,hδ,A,hA,W⟩ := actual_partial_chart_uniform_original_physical_remainder (R:=R) B
  obtain ⟨r₀,hr₀,windows⟩ := atlas δ hδ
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
  obtain ⟨P⟩ := windows r hr small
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

theorem original_actual_normalized_global_weak_fitted
    (G : PhysicalGeodesicHistory R) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (τ C F tol : ℝ) (_τ0 : 0<τ) (C0 : 0≤C) (F0 : 0≤F) (tol0 : 0≤tol)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a : ℕ→ℝ) (a0 : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0)) (_hs : ∀ n q,(R.cell n q).S.h≤a n)
    (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (metric : ContDiff ℝ 5 G.g) (connection : ContDiff ℝ 3 G.Γ)
    (frame : ∀ t,|t|≤τ→∀ c∈tsupport φ,∃ J : Coord≃L[ℝ]Coord,
      ‖(J : Coord→L[ℝ]Coord)-ContinuousLinearMap.id ℝ Coord‖≤tol ∧
      ‖(J : Coord→L[ℝ]Coord)‖≤3/2 ∧ ‖(J.symm : Coord→L[ℝ]Coord)‖≤2 ∧
      G.g (t,c)=chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous)
    (localComparison : FittedLocalComparison G z φ a τ tol) :
    (∀ t,|t|≤τ→Tendsto (fun n=>G.sampledAction φ z n t) atTop (𝓝 (actualTestedContinuumAction G φ t))) := by
  obtain ⟨lam,l0,L⟩ := actual_flat_lorentz_bounded_below
  let m := lam/2
  have m0 : 0<m := half_pos l0
  have low (v : Coord) : (2*m)*‖v‖≤‖flatPairContinuous v‖ := by
    rw [show 2*m=lam from by unfold m; ring]
    exact L v
  have g2 : ContDiff ℝ 2 G.g := metric.of_le (by norm_num)
  have Γ2 : ContDiff ℝ 2 G.Γ := connection.of_le (by norm_num)
  have weak (t : ℝ) (ht : |t|≤τ) : Tendsto (fun n=>G.sampledAction φ z n t)
      atTop (𝓝 (actualTestedContinuumAction G φ t)) := by
    let K : Set NormalChartParameters := {t}×ˢtsupport φ
    have hK : IsCompact K := isCompact_singleton.prod compact
    have kScope (x : Coord) (hx : x∈tsupport φ) : (t,x)∈K := ⟨mem_singleton _,hx⟩
    obtain ⟨Cvol,Cv0,rD,rd0,assemble⟩ := original_registered_normalized_comparisons_create_eventual_atlas
      G t z φ a K hK g2 Γ2 m m0 low kScope
    obtain ⟨D,D0,rP,rp0,partition⟩ := original_actual_registered_normalized_finite_partition
      G t φ smooth compact g2 Γ2 m tol m0 tol0 (frame t ht)
    obtain ⟨b,b0,B,build⟩ := localComparison t ht m m0
    apply original_actual_physical_weak_limit_on_fitted_partial_atlas G t z φ C F Cvol 1536 b
      C0 F0 Cv0 (by norm_num) b0 shape testBound U hU scope a a0 vanish B
    intro δ δ0
    obtain ⟨rC,rc0,compare⟩ := build δ δ0
    let r₀ := min rD (min rP rC)
    have r0 : 0<r₀ := lt_min rd0 (lt_min rp0 rc0)
    refine ⟨r₀,r0,?_⟩
    intro r hr rr
    have rd : r≤rD := rr.trans (min_le_left _ _)
    have rp : r≤rP := rr.trans ((min_le_right _ _).trans (min_le_left _ _))
    have rc : r≤rC := rr.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨P⟩ := partition r hr rp
    exact assemble D D0 r hr rd tol δ b B P (compare D D0 r hr rc P)
  exact weak

#print axioms original_actual_normalized_global_weak_fitted

theorem original_actual_normalized_global_weak_and_two_variations_fitted
    (G : PhysicalGeodesicHistory R) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (τ C F tol : ℝ) (τ0 : 0<τ) (C0 : 0≤C) (F0 : 0≤F) (tol0 : 0≤tol)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a : ℕ→ℝ) (a0 : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0)) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (metric : ContDiff ℝ 5 G.g) (connection : ContDiff ℝ 3 G.Γ)
    (frame : ∀ t,|t|≤τ→∀ c∈tsupport φ,∃ J : Coord≃L[ℝ]Coord,
      ‖(J : Coord→L[ℝ]Coord)-ContinuousLinearMap.id ℝ Coord‖≤tol ∧
      ‖(J : Coord→L[ℝ]Coord)‖≤3/2 ∧ ‖(J.symm : Coord→L[ℝ]Coord)‖≤2 ∧
      G.g (t,c)=chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous)
    (localComparison : FittedLocalComparison G z φ a τ tol)
    (scale : ∀ n q i j,ContDiff ℝ 3 (G.edge n q i j).scale)
    (dir : ∀ n q i j,ContDiff ℝ 3 (G.edge n q i j).direction)
    (strictArea : ∀ n h t,|t|≤τ→0<RegisteredHingeArea.gramDet (G.hingeSquaredSides n h t))
    (strictAngle : ∀ n h t,|t|≤τ→∀ i,
      let D := R.registry n; let A := physicalAnchor D.A (D.ref h)
      let X := D.indexedIncidence h
      G.squaredEdges n (R.incidentCell n h i) t∈A.strictEdgeWedge (X i).after (X i).ray (X (finRotate _ i)).ray)
    (exactArea : ∃ A≥0,∀ n h t,|t|≤τ→∀ j≤(3:ℕ),
        |iteratedDeriv j (G.hingeNormalizedArea n h) t|≤A)
    (exactAngle : ∃ B≥0,∀ n h t,|t|≤τ→∀ j≤(3:ℕ),
        |iteratedDeriv j (G.hingeDefect n h) t|≤B*((R.registry n).localHingeScale h)^2)
    (T₀ : ℝ) (smaller : τ<T₀)
    (det : ∀ t∈Ioo (-T₀) T₀,∀ x∈tsupport φ,Matrix.det (historyCoordinateComponents G t x : Matrix4)<0) :
    (∀ t,|t|≤τ→Tendsto (fun n=>G.sampledAction φ z n t) atTop (𝓝 (actualTestedContinuumAction G φ t))) ∧
    Tendsto (fun n=>iteratedDeriv 1 (G.sampledAction φ z n) 0)
      atTop (𝓝 (iteratedDeriv 1 (actualTestedContinuumAction G φ) 0)) ∧
    Tendsto (fun n=>iteratedDeriv 2 (G.sampledAction φ z n) 0)
      atTop (𝓝 (iteratedDeriv 2 (actualTestedContinuumAction G φ) 0)) := by
  have weak := original_actual_normalized_global_weak_fitted G z φ τ C F tol τ0 C0 F0 tol0 shape testBound U hU scope
    a a0 vanish hs smooth compact metric connection frame localComparison
  obtain ⟨B,hB,third⟩ := original_physical_geodesic_adaptive_uniform_action_third G φ z τ C F C0 F0
    a a0 hs shape U hU scope testBound scale dir (metric.of_le (by norm_num)) connection strictArea strictAngle exactArea exactAngle
  obtain ⟨D,hD,bulk⟩ := original_actual_continuum_action_compact_third_bound G φ (smooth.of_le (by simp)) compact τ T₀ smaller metric det
  exact ⟨weak,original_weak_history_local_first_and_second (G.sampledAction φ z)
    (actualTestedContinuumAction G φ) τ B D τ0 hB hD weak third bulk⟩

#print axioms registered_fixed_radius_forces_zero_reference
#print axioms original_actual_physical_weak_limit_on_fitted_partial_atlas
#print axioms original_actual_normalized_global_weak_and_two_variations_fitted
end
end SAQG.Sections.Gravity.ReggeInterpolation
