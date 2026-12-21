import Gravity.Section08TransportedLocalWeakFlux

/-! Actual weak limit on the local oriented reconstruction with open
halo, evaluated by its own piecewise Regge interpolation. The
continuum weak convergence is derived from the source's exact ten
edge interpolants and actual chart Green identity. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology Function ContDiff
noncomputable section
set_option maxHeartbeats 2350000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem original_actual_recharted_active_weak_limit
    (K : ∀ n,Q n→Prop) (Ψ : Coord→Coord)
    [∀ n,Fintype {q : Q n // K n q}] [∀ n,DecidableEq {q : Q n // K n q}]
    [∀ n,Fintype ((R.face n).RetainedPair (K n))]
    [∀ n,Fintype ((R.face n).RetainedExposed (K n))] [∀ n,DecidableEq (H n)]
    [∀ n,Fintype {h : H n // OriginalFullStarRetained R n (K n) h}]
    (P : ∀ n,ActualOrientedLocalMesh R n (K n) Ψ)
    (fallback : ∀ n,{q : Q n // K n q})
    (disj : ∀ n,Pairwise (Disjoint on fun q=>interior ((P n).cellPath q 1).S.physicalSimplex))
    (φ : Coord→ℝ) (hφ : ContDiff ℝ 2 φ) (compact : HasCompactSupport φ)
    (cover : ∀ n,tsupport φ⊆⋃ q,((P n).cellPath q 1).S.physicalSimplex)
    (halo : ∀ n t i,originalRestrictedStarLabel R n (K n) t i=none→Disjoint (tsupport φ)
      ((((P n).facePath 1 t).facet.triangleProperParam i).embed '' solid 2))
    (exterior : ∀ n (e : (R.face n).RetainedExposed (K n)),Disjoint (tsupport φ)
      ((((P n).cellPath (((P n).chartedFaceIncidences 1 ⟨zero_le_one,le_rfl⟩).occurrence (.inr e)).1 1).S.boundaryProperParam
        (((P n).chartedFaceIncidences 1 ⟨zero_le_one,le_rfl⟩).occurrence (.inr e)).2).embed '' solid 3))
    (p : Coord→EdgeMetric Coord) (hp : ContDiff ℝ 2 p)
    (sym : ∀ x u v,p x u v=p x v u) (patch : Set Coord)
    (L C : ℝ) (hL : 0≤L) (hC : 0≤C) (lip : metricLipschitzOn p patch L)
    (a : ℕ→ℝ) (nonneg : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0))
    (cellBall : ∀ n q,let S := ((P n).cellPath q 1).S; closedBall S.base S.h⊆patch)
    (cellSize : ∀ n q,((P n).cellPath q 1).S.h≤a n)
    (cellShape : ∀ n q,‖(((P n).cellPath q 1).S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    Tendsto (fun n=>∑ h : {h : H n // OriginalFullStarRetained R n (K n) h},
        2*(P n).activeChartDefect 1 p h*(∫ x,φ x ∂(actual_charted_closed_star_plane (R.registry n)
          (fun t=>K n ((R.face n).occurrence (.inl (t,true))).1 ∧ K n ((R.face n).occurrence (.inl (t,false))).1)
          ((P n).facePath 1) h.1 h.2).triangle.measure)) atTop
      (𝓝 (invariantVolumeFactor*(∫ x,classicalFlatScalar inverseBackground (fun y i j=>p y (axis i) (axis j)) x*φ x))) := by
  let qcell := fun n q=>((P n).cellPath q 1).S
  let sel := fun n=>selectPhysicalCell (fallback n) (qcell n)
  let v := fun n x i j=>selectedInterpolation sel p n x (axis i) (axis j)
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have T : TestedRefinement sel patch φ C := by
    refine ⟨a,vanish,nonneg,?_⟩
    intro n x hx
    let q := firstRegion (fallback n) (fun q=>(qcell n q).physicalSimplex) x
    have hEq : sel n x=qcell n q := rfl
    have hloc : x∈(sel n x).physicalSimplex :=
      selectPhysicalCell_contains (fallback n) (qcell n) x (cover n hx)
    rw [(sel n x).physicalSimplex_eq_registeredHull] at hloc
    rw [hEq] at hloc
    exact ⟨hloc,cellBall n q,cellSize n q,cellShape n q⟩
  have bulk := bulk_weak_interpolation inverseBackground sel p patch φ L C hL hC hp.continuous
    (fun i j=>(hp.clm_apply contDiff_const).clm_apply contDiff_const) sym lip hφ compact T
    (fun n i j=>measurable_selectPhysicalInterpolation (fallback n) (qcell n) p (axis i) (axis j))
  have ident (n : ℕ) :
      invariantVolumeFactor*weakFlatScalar inverseBackground (v n) φ=
        ∑ h : {h : H n // OriginalFullStarRetained R n (K n) h},
          2*(P n).activeChartDefect 1 p h*(∫ x,φ x ∂(actual_charted_closed_star_plane (R.registry n)
            (fun t=>K n ((R.face n).occurrence (.inl (t,true))).1 ∧ K n ((R.face n).occurrence (.inl (t,false))).1)
            ((P n).facePath 1) h.1 h.2).triangle.measure) := by
    have B (q : {q : Q n // K n q}) (i j : Fin 4) :
        (fun x=>v n x i j)=ᵐ[volume.restrict (qcell n q).physicalSimplex]
          (fun _=>interpolant (qcell n q) p (axis i) (axis j)) := by
      filter_upwards [selectPhysicalCell_ae (fallback n) (qcell n) (disj n) q] with x hx
      exact congrArg (fun S : AffineCell=>interpolant S p (axis i) (axis j)) hx
    have Y := (P n).charted_partial_atlas_exact_weak_flux 1 one p (v n) φ hφ (disj n) B (halo n) (exterior n)
    rwa [weakFlatScalarOn_eq_of_support _ _ _ _ (cover n)] at Y
  have H' := (tendsto_const_nhds (x:=invariantVolumeFactor )).mul bulk
  change Tendsto (fun n=>invariantVolumeFactor*weakFlatScalar inverseBackground (v n) φ) atTop _ at H'
  simp_rw [ident] at H'
  exact H'

#print axioms original_actual_recharted_active_weak_limit
end
end SAQG.Sections.Gravity.ReggeInterpolation
