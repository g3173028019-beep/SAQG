import Gravity.Section08ActualAtlasLocalization
import Gravity.Section08LocalCenteredVariations
import Gravity.Section08ActualAdaptiveThirdBridge

/-! The mesh-weak passage and uniform differentiated action are both
about the same original sampled geodesic-history action. The actual
continuum density and compact third bound are kept at the same time. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes GeodesicRescaled
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1700000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
variable [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)]
variable [∀ n,Fintype (T n)] [∀ n,Fintype (E n)] [∀ n,DecidableEq (H n)]

def actualTestedContinuumAction (G : PhysicalGeodesicHistory R) (φ : Coord→ℝ) (t : ℝ) : ℝ :=
  ∫ x,φ x*actualSmoothCoordinateCurvatureDensity (historyCoordinateComponents G t) x

theorem original_actual_controlled_atlas_weak_and_both_variations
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
      Nonempty (ActualNormalAtlasRadiusWitness G t z φ r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB))
    (a : ℕ→ℝ) (ha : ∀ n,0≤a n) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (scale : ∀ n q i j,ContDiff ℝ 3 (G.edge n q i j).scale)
    (dir : ∀ n q i j,ContDiff ℝ 3 (G.edge n q i j).direction)
    (metric : ContDiff ℝ 3 G.g) (connection : ContDiff ℝ 3 G.Γ)
    (strictArea : ∀ n h t,|t|≤τ→0<RegisteredHingeArea.gramDet (G.hingeSquaredSides n h t))
    (strictAngle : ∀ n h t,|t|≤τ→∀ i,
      let D := R.registry n; let A := physicalAnchor D.A (D.ref h)
      let X := D.indexedIncidence h
      G.squaredEdges n (R.incidentCell n h i) t∈A.strictEdgeWedge (X i).after (X i).ray (X (finRotate _ i)).ray)
    (exactArea : ∃ A≥0,∀ n h t,|t|≤τ→∀ j≤(3:ℕ),
        |iteratedDeriv j (G.hingeNormalizedArea n h) t|≤A)
    (exactAngle : ∃ B≥0,∀ n h t,|t|≤τ→∀ j≤(3:ℕ),
        |iteratedDeriv j (G.hingeDefect n h) t|≤B*((R.registry n).localHingeScale h)^2)
    (D : ℝ) (hD : 0≤D)
    (bulk : ∀ t,|t|≤τ→ContDiffAt ℝ 3 (actualTestedContinuumAction G φ) t ∧
      |iteratedDeriv 3 (actualTestedContinuumAction G φ) t|≤D) :
    (∀ t,|t|≤τ→Tendsto (fun n=>G.sampledAction φ z n t) atTop (𝓝 (actualTestedContinuumAction G φ t))) ∧
    Tendsto (fun n=>iteratedDeriv 1 (G.sampledAction φ z n) 0)
      atTop (𝓝 (iteratedDeriv 1 (actualTestedContinuumAction G φ) 0)) ∧
    Tendsto (fun n=>iteratedDeriv 2 (G.sampledAction φ z n) 0)
      atTop (𝓝 (iteratedDeriv 2 (actualTestedContinuumAction G φ) 0)) := by
  have weak (t : ℝ) (ht : |t|≤τ) : Tendsto (fun n=>G.sampledAction φ z n t)
      atTop (𝓝 (actualTestedContinuumAction G φ t)) :=
    actual_original_tested_action_weak_limit_from_controlled_atlas G t z φ C F Cvol Jb Lbound r₀
      hC hF hCvol hJb hLbound hr₀ shape testBound U hU scope S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB
      hμ hAb hStep hRef hRem hGeo hArea hDel hLin (atlas t ht)
  obtain ⟨B,hB,m⟩ := original_physical_geodesic_adaptive_uniform_action_third G φ z τ C F hC hF
    a ha hs shape U hU scope testBound scale dir metric connection strictArea strictAngle exactArea exactAngle
  exact ⟨weak,original_weak_history_local_first_and_second (G.sampledAction φ z)
    (actualTestedContinuumAction G φ) τ B D hτ hB hD weak m bulk⟩

#print axioms original_actual_controlled_atlas_weak_and_both_variations
end
end SAQG.Sections.Gravity.ReggeInterpolation
