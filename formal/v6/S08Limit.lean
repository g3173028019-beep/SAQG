import S08Branch
import Atlas8

/-! The actual smooth-history limit. A finite initial segment need not be
regular in the stored parameterization or lie in any small-scale tube.
The remaining weak-atlas premise has its Taylor tolerance fixed before
the choice of the chart radius. -/
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 750

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def PhysicalGeodesicHistory.nativeTail (G : PhysicalGeodesicHistory R) (k : ℕ) :
    PhysicalGeodesicHistory (R.actualTail k) where
  g := G.g
  Γ := G.Γ
  metric_symm := G.metric_symm
  connection_koszul := G.connection_koszul
  edge n := G.edge (n+k)
  metric n := G.metric (n+k)
  connection n := G.connection (n+k)
  start n := G.start (n+k)
  direction n := G.direction (n+k)
  pos n := G.pos (n+k)
  orientation_registered n := G.orientation_registered (n+k)

variable [fq : ∀ n,Fintype (Q n)] [dq : ∀ n,DecidableEq (Q n)]
  [fh : ∀ n,Fintype (H n)]

theorem native_eventual_action_third
    (G : PhysicalGeodesicHistory R) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (τ C F : ℝ) (τ0 : 0<τ) (C0 : 0≤C) (F0 : 0≤F)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a : ℕ→ℝ) (a0 : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0)) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (g6 : ContDiff ℝ 6 G.g) (nd : ∀ p,(frozenCovectorMatrix (G.g p)).det≠0)
    (hz : ∀ n h,z n h∈solid 2)
    (T₀ D : ℝ) (hD : 0≤D) (smaller : τ<T₀)
    (K : FrozenShapeClass G z T₀ D) (N : ℕ)
    (star : ∀ n h,((R.registry n).walk h).length≤N)
    (frozen : ∀ n h t,t∈Ioo (-T₀) T₀ →
      PhysicalFrozenTaylorAdmissible G n h t (R.hingeSample z n h)) :
    ∃ B≥0, ∃ k : ℕ, ∀ n t,|t|≤τ→ContDiffAt ℝ 3 (G.sampledAction φ z (n+k)) t ∧
      |iteratedDeriv 3 (G.sampledAction φ z (n+k)) t|≤B := by
  have anchor (n : ℕ) (h : H n) : ‖R.hingeSample z n h‖≤D :=
    (K.boundedA _ (K.containsA n h) 0).1
  obtain ⟨δ,d0,A,hA,B,hB,bound⟩ :=
    native_hinge_jets G g6 nd z hz T₀ D τ hD (τ0.trans smaller).le smaller anchor K N star frozen
  obtain ⟨k,hk⟩ := eventually_atTop.1 (vanish.eventually (gt_mem_nhds d0))
  have tiny (n : ℕ) (h : H (n+k)) : (R.registry (n+k)).localHingeScale h≤δ :=
    ((R.face (n+k)).localHingeScale_le_global_max (R.registry (n+k)) (a (n+k)) (hs (n+k)) h).trans
      (show a (n+k)<δ from hk (n+k) (Nat.le_add_left k n)).le
  let iq : ∀ n,Fintype (Q (n+k)) := fun n=>fq (n+k)
  let idq : ∀ n,DecidableEq (Q (n+k)) := fun n=>dq (n+k)
  let ih : ∀ n,Fintype (H (n+k)) := fun n=>fh (n+k)
  refine ⟨16*(F*A*B)*(physicalAdaptiveCountConstant C*(volume : Measure Coord).real U),
    by positivity [physicalAdaptiveCountConstant_nonneg C],k,?_⟩
  exact @physical_geodesic_adaptive_third (fun n=>Q (n+k)) (fun n=>T (n+k))
    (fun n=>E (n+k)) (fun n=>H (n+k)) (R.actualTail k) iq ih idq
    (G.nativeTail k) φ (fun n=>z (n+k)) τ C F A B C0 F0 hA hB
    (fun n=>a (n+k)) (fun n=>a0 (n+k)) (fun n=>hs (n+k)) (fun n=>shape (n+k))
    U hU (fun n=>scope (n+k)) (fun n=>testBound (n+k))
    (fun n h t ht => (bound (n+k) h (tiny n h) t ht).1.1)
    (fun n h t ht => (bound (n+k) h (tiny n h) t ht).2.1)
    (fun n h t ht => (bound (n+k) h (tiny n h) t ht).1.2)
    (fun n h t ht => (bound (n+k) h (tiny n h) t ht).2.2)

variable [∀ n,Fintype (T n)] [∀ n,Fintype (E n)] [∀ n,DecidableEq (H n)]

theorem native_weak_and_two_variations
    (G : PhysicalGeodesicHistory R) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (τ C F tol : ℝ) (τ0 : 0<τ) (C0 : 0≤C) (F0 : 0≤F) (tol0 : 0≤tol)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a : ℕ→ℝ) (a0 : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0)) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (g6 : ContDiff ℝ 6 G.g) (nd : ∀ p,(frozenCovectorMatrix (G.g p)).det≠0)
    (frame : ∀ t,|t|≤τ→∀ c∈tsupport φ,∃ J : Coord≃L[ℝ]Coord,
      ‖(J : Coord→L[ℝ]Coord)-ContinuousLinearMap.id ℝ Coord‖≤tol ∧
      ‖(J : Coord→L[ℝ]Coord)‖≤3/2 ∧ ‖(J.symm : Coord→L[ℝ]Coord)‖≤2 ∧
      G.g (t,c)=chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous)
    (localComparison : FittedLocalComparison G z φ a τ tol)
    (hz : ∀ n h,z n h∈solid 2)
    (T₀ D : ℝ) (hD : 0≤D) (smaller : τ<T₀)
    (K : FrozenShapeClass G z T₀ D) (N : ℕ)
    (star : ∀ n h,((R.registry n).walk h).length≤N)
    (frozen : ∀ n h t,t∈Ioo (-T₀) T₀ →
      PhysicalFrozenTaylorAdmissible G n h t (R.hingeSample z n h))
    (det : ∀ t∈Ioo (-T₀) T₀,∀ x∈tsupport φ,Matrix.det (historyCoordinateComponents G t x : Matrix4)<0) :
    (∀ t,|t|≤τ→Tendsto (fun n=>G.sampledAction φ z n t) atTop (𝓝 (actualTestedContinuumAction G φ t))) ∧
    Tendsto (fun n=>iteratedDeriv 1 (G.sampledAction φ z n) 0)
      atTop (𝓝 (iteratedDeriv 1 (actualTestedContinuumAction G φ) 0)) ∧
    Tendsto (fun n=>iteratedDeriv 2 (G.sampledAction φ z n) 0)
      atTop (𝓝 (iteratedDeriv 2 (actualTestedContinuumAction G φ) 0)) := by
  have g5 : ContDiff ℝ 5 G.g := g6.of_le (by decide)
  have Γ3 : ContDiff ℝ 3 G.Γ :=
    (actual_physical_Koszul_connection_C5 G.g G.Γ g6 nd G.connection_koszul).of_le (by decide)
  have weak := original_actual_normalized_global_weak_fitted G z φ τ C F tol τ0 C0 F0 tol0
    shape testBound U hU scope a a0 vanish hs smooth compact g5 Γ3 frame localComparison
  obtain ⟨B,hB,k,third⟩ := native_eventual_action_third G z φ τ C F τ0 C0 F0
    shape testBound U hU scope a a0 vanish hs g6 nd hz T₀ D hD smaller K N star frozen
  obtain ⟨L,hL,bulk⟩ := original_actual_continuum_action_compact_third_bound G φ
    (smooth.of_le (by simp)) compact τ T₀ smaller g5 det
  obtain ⟨first,second⟩ := original_weak_history_local_first_and_second
    (fun n=>G.sampledAction φ z (n+k)) (actualTestedContinuumAction G φ)
    τ B L τ0 hB hL (fun t ht => (weak t ht).comp (tendsto_add_atTop_nat k)) third bulk
  exact ⟨weak,(tendsto_add_atTop_iff_nat k).mp first,(tendsto_add_atTop_iff_nat k).mp second⟩

#print axioms native_eventual_action_third
#print axioms native_weak_and_two_variations
end
end SAQG.Sections.Gravity.ReggeInterpolation
