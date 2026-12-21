import Gravity.Section08ActualBulkTimeBound
import Gravity.Section08RestrictedAtlasLimit

/-! Same original action, now with support-restricted chart registries
and a continuum third time derivative derived from the actual smooth
metric on the true compact test, not supplied as a hypothesis. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes GeodesicRescaled
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1700000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
variable [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)]

theorem original_actual_restricted_atlas_both_variations_from_smooth_bulk
    (G : PhysicalGeodesicHistory R) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (τ C F Cvol Jb Lbound r₀ : ℝ) (hτ : 0<τ) (hC : 0≤C) (hF : 0≤F)
    (hCvol : 0≤Cvol) (hJb : 0≤Jb) (hLbound : 0≤Lbound) (hr₀ : 0<r₀)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (S : ℕ) (Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB : ℝ)
    (hμ : 0<μ) (hAb : 0≤Ab) (hStep : 0≤Step) (hRef : 0≤RefB)
    (hRem : 0≤Rem) (hGeo : 0≤Geo) (hArea : 0≤AreaB) (hDel : 0≤AreaDelta) (hLin : 0≤LinB)
    (atlas : ∀ t,|t|≤τ→∀ δ>0,∀ r>0,r≤r₀ →
      Nonempty (ActualRestrictedRadiusWitness G t z φ r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB))
    (a : ℕ→ℝ) (ha : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0)) (hs : ∀ n q,(R.cell n q).S.h≤a n)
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
    original_actual_tested_weak_limit_from_restricted_atlas G t z φ C F Cvol Jb Lbound r₀
      hC hF hCvol hJb hLbound hr₀ shape testBound U hU scope a ha vanish hs S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB
      hμ hAb hStep hRef hRem hGeo hArea hDel hLin (atlas t ht)
  obtain ⟨B,hB,m⟩ := original_physical_geodesic_adaptive_uniform_action_third G φ z τ C F hC hF
    a ha hs shape U hU scope testBound scale dir (metric.of_le (by norm_num)) connection strictArea strictAngle exactArea exactAngle
  obtain ⟨D,hD,bulk⟩ := original_actual_continuum_action_compact_third_bound G φ hφ compact τ T₀ smaller metric det
  exact ⟨weak,original_weak_history_local_first_and_second (G.sampledAction φ z)
    (actualTestedContinuumAction G φ) τ B D hτ hB hD weak m bulk⟩

#print axioms original_actual_restricted_atlas_both_variations_from_smooth_bulk
end
end SAQG.Sections.Gravity.ReggeInterpolation
