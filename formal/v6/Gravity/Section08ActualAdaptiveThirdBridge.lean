import Gravity.Section08ActualHingeThirdAngleJets
import Gravity.Section08CommonRegisteredGeodesicReadback

/-! Original §8 lines 2221–2234: no assumed third angle/area jet is
needed once the common rescaled actual BVP chart and its registered
compact branch controls have been supplied. -/
open Filter Set MeasureTheory
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem original_actual_third_angle_from_registered_rescaled_BVP
    (U : UniformChart (ℝ×(P×ℝ)) Coord) (G : PhysicalGeodesicHistory R)
    (m : ∀ n (h : H n),Fin ((R.registry n).walk h).length→CommonWedgeControls P)
    (anchor : ∀ n,H n→Coord) (K : Set (CommonWedgeControls P)) (hK : IsCompact K)
    (A T₀ r : ℝ) (hA : 0<A) (time : r<T₀) (N : ℕ)
    (star : ∀ n h,((R.registry n).walk h).length≤N)
    (marks : ∀ n h i,m n h i∈K)
    (scale : ∀ n h,(R.registry n).localHingeScale h≤A)
    (linearMap : ∀ n h i, let D := R.registry n; let X := D.indexedIncidence h
      (m n h i).2=normalizedPhysicalGram (X i).after (D.localHingeScale h)
       (normalizedWedgeFrame (physicalAnchor D.A (D.ref h)) (D.localHingeScale h)
        (X i).ray (X (finRotate _ i)).ray))
    (so : ContDiff ℝ 5 U.scale) (ori : ContDiff ℝ 5 U.origin)
    (dir : ContDiff ℝ 5 U.direction) (conn : ContDiff ℝ 5 U.Γ) (met : ContDiff ℝ 5 U.g)
    (strict : ∀ a∈Icc (-A) A,∀ q∈K,∀ t∈Icc (-T₀) T₀,
      commonActualWedgeGram U (a,(q,t))∈wedgeStrict)
    (registered : ∀ n (h : H n) t i j k, let p := (m n h i).1 j k
      let S := ((R.registry n).indexedIncidence h i).after; let a := (R.registry n).localHingeScale h
      U.scale (a,(p,t))=a ∧ U.origin (a,(p,t))=S.vertex j ∧
      U.scale (a,(p,t)) • U.direction (a,(p,t))=S.vertex k-S.vertex j ∧
      (∀ x,U.g ((a,(p,t)),x)=G.g (t,x)) ∧ (∀ x,U.Γ ((a,(p,t)),x)=G.Γ (t,x)))
    (M κ : ℝ) (hM : 0≤M)
    (smoothPhysical : ∀ t,ContDiff ℝ 1 (fun x=>G.g (t,x)))
    (scaleChart : ∀ n (h : H n) t i j k, let p := (m n h i).1 j k
      let S := ((R.registry n).indexedIncidence h i).after; let a := (R.registry n).localHingeScale h
      let c := anchor n h
      ∀ᶠ s in 𝓝 (0:ℝ),U.scale (s,(p,t))=s ∧
        U.origin (s,(p,t))=c+s • normalizedHingeOriginOffset S a c j ∧
        U.direction (s,(p,t))=normalizedHingeEdgeVector S a j k ∧
        ∀ x,U.g ((s,(p,t)),x)=G.g (t,x))
    (tube : ∀ n (h : H n) t i j k, let p := (m n h i).1 j k
      ∀ᶠ s in 𝓝 (0:ℝ),∃ B : MetricTubeBounds U (s,(p,t)),B.M≤M ∧ B.κ≤κ)
    (hg : ∀ n h t,t∈Ioo (-T₀) T₀ →DifferentiableAt ℝ (fun x=>G.g (t,x)) (anchor n h))
    (hDet : ∀ n h t,t∈Ioo (-T₀) T₀ →(frozenCovectorMatrix (G.g (t,anchor n h))).det≠0)
    (frozen : ∀ n h t,t∈Ioo (-T₀) T₀ →PhysicalFrozenTaylorAdmissible G n h t (anchor n h)) :
    ∃ B≥0,∀ n h t,|t|≤r→∀ j≤(3:ℕ),
      |iteratedDeriv j (G.hingeDefect n h) t|≤B*((R.registry n).localHingeScale h)^2 := by
  exact original_actual_uniform_third_hinge_angle_jets U G m anchor K hK A T₀ r hA time N
    star marks scale linearMap so ori dir conn met strict
    (fun n h t=>original_commonHingeCircuit_readback_from_same_BVP U G m n h t (registered n h t))
    (fun n h t _=>original_actual_hinge_circuit_zero_and_affine_scale_jet U G m n h t (anchor n h)
      M κ hM (smoothPhysical t) (scaleChart n h t) (tube n h t)) hg hDet frozen

/-- Adapter to the canonical action and exact owner-volume counting.
The two existential statements are the previous two actual analytic
results; unlike the old adapter no per-cell constants are carried
forward to the global owner sum. -/
theorem original_physical_geodesic_adaptive_uniform_action_third
    [∀ n,Fintype (Q n)] [∀ n,Fintype (H n)] [∀ n,DecidableEq (Q n)]
    (G : PhysicalGeodesicHistory R) (φ : Coord→ℝ) (z : ∀ n,H n→Ref 2)
    (r C F : ℝ) (hC : 0≤C) (hF : 0≤F)
    (a : ℕ→ℝ) (ha : ∀ n,0≤a n) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (hφ : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (scale : ∀ n q i j,ContDiff ℝ 3 (G.edge n q i j).scale)
    (dir : ∀ n q i j,ContDiff ℝ 3 (G.edge n q i j).direction)
    (metric : ContDiff ℝ 3 G.g) (connection : ContDiff ℝ 3 G.Γ)
    (strictArea : ∀ n h t,|t|≤r→0<RegisteredHingeArea.gramDet (G.hingeSquaredSides n h t))
    (strictAngle : ∀ n h t,|t|≤r→∀ i,
      let D := R.registry n; let A := physicalAnchor D.A (D.ref h)
      let X := D.indexedIncidence h
      G.squaredEdges n (R.incidentCell n h i) t∈A.strictEdgeWedge (X i).after (X i).ray (X (finRotate _ i)).ray)
    (exactArea : ∃ A≥0,∀ n h t,|t|≤r→∀ j≤(3:ℕ),
        |iteratedDeriv j (G.hingeNormalizedArea n h) t|≤A)
    (exactAngle : ∃ B≥0,∀ n h t,|t|≤r→∀ j≤(3:ℕ),
        |iteratedDeriv j (G.hingeDefect n h) t|≤B*((R.registry n).localHingeScale h)^2) :
    ∃ B≥0,∀ n t,|t|≤r→ContDiffAt ℝ 3 (G.sampledAction φ z n) t ∧
      |iteratedDeriv 3 (G.sampledAction φ z n) t|≤B := by
  obtain ⟨A,hA,aJ⟩ := exactArea
  obtain ⟨B,hB,bJ⟩ := exactAngle
  exact ⟨_,by positivity [physicalAdaptiveCountConstant_nonneg C],physical_geodesic_adaptive_third_of_actual_controls
    G φ z r C F A B hC hF hA hB a ha hs shape U hU scope hφ
    scale dir metric connection strictArea strictAngle aJ bJ⟩

#print axioms original_actual_third_angle_from_registered_rescaled_BVP
#print axioms original_physical_geodesic_adaptive_uniform_action_third
end
end SAQG.Sections.Gravity.ReggeInterpolation
