import S08Readback

/-! §8.5. Start with the mesh, an interior scalar test and the metric
alone. The registered circuit gives its own orientations. A pointwise
metric identity on a slice fixes the connection and the measured action
there, even for two histories with different valid initial levels. -/
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled GeodesicBVP RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem native_metric_common_level [∀ n,Fintype (H n)]
    (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (k l : ℕ) (G : PhysicalGeodesicHistory (R.actualTail k)) (J : PhysicalGeodesicHistory (R.actualTail l))
    (n m : ℕ) (same : n+k=m+l) (t u : ℝ)
    (metric : ∀ x,G.g (t,x)=J.g (u,x))
    (nd : ∀ x,(frozenCovectorMatrix (G.g (t,x))).det≠0) :
    G.sampledAction φ (fun i=>z (i+k)) n t=J.sampledAction φ (fun i=>z (i+l)) m u := by
  let g : ℝ×Coord→EdgeMetric Coord := fun p=>G.g (t,p.2)
  let A : ℝ×Coord→Connection Coord := fun p=>G.Γ (t,p.2)
  let B : ℝ×Coord→Connection Coord := fun p=>J.Γ (u,p.2)
  have ndeg (p : ℝ×Coord) : (frozenCovectorMatrix (g p)).det≠0 := nd p.2
  have ha : NativeKoszul g A := fun _=>G.connection_koszul t
  have hb : NativeKoszul g B := by
    rw [show g=(fun p : ℝ×Coord => J.g (u,p.2)) from funext fun p=>metric p.2]
    exact fun _=>J.connection_koszul u
  have eq : A=B := (nativeLeviCivita_unique g ndeg A ha).trans (nativeLeviCivita_unique g ndeg B hb).symm
  exact native_common_level_action z φ k l G J n m same t u metric (fun x=>congrFun eq (0,x))

variable [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)]
  [∀ n,Fintype (T n)] [∀ n,Fintype (E n)]
  [∀ n,Fintype (H n)] [∀ n,DecidableEq (H n)]

theorem native_metric_weak_limit
    (C : ℝ) (Cp : 0<C) (S : UniformCausalShape R)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U) :
    ∃ ε>0, ∀ (g : ℝ×Coord→EdgeMetric Coord) (φ : Coord→ℝ) (a : ℕ→ℝ),
      (∀ n,0≤a n) → Tendsto a atTop (𝓝 0) → (∀ n q,(R.cell n q).S.h≤a n) →
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ContDiff ℝ 6 g → (∀ p,SymEdge (g p)) →
      (∀ p,(frozenCovectorMatrix (g p)).det≠0) → InteriorConformingTail R φ →
      (∀ x∈U,‖g (0,x)-flatPairContinuous‖<ε) →
      ∃ k : ℕ, ∃ G : PhysicalGeodesicHistory (R.actualTail k), ∃ τ>0,
      (∀ t,|t|≤τ→∀ x,G.g (t,x)=g (t,x) ∧ G.Γ (t,x)=nativeLeviCivita g (t,x)) ∧
      (∀ t,|t|≤τ→Tendsto (fun n=>G.sampledAction φ (fun m=>z (m+k)) n t)
        atTop (𝓝 (nativeContinuumAction g φ t))) ∧
      Tendsto (fun n=>iteratedDeriv 1 (G.sampledAction φ (fun m=>z (m+k)) n) 0)
        atTop (𝓝 (iteratedDeriv 1 (nativeContinuumAction g φ) 0)) ∧
      Tendsto (fun n=>iteratedDeriv 2 (G.sampledAction φ (fun m=>z (m+k)) n) 0)
        atTop (𝓝 (iteratedDeriv 2 (nativeContinuumAction g φ) 0)) := by
  obtain ⟨ε,ep,run⟩ := native_metric_to_weak_and_two_variations C Cp S
    (native_signed_mesh R) shape z hz U hU scope
  refine ⟨ε,ep,?_⟩
  intro g φ a a0 vanish hs smooth compact g6 sym nd interior small
  apply run g φ a a0 vanish hs smooth compact g6 sym nd interior
  obtain ⟨ρ,hρ,tail⟩ := interior
  obtain ⟨n,coverage,_⟩ := tail.exists
  intro x hx
  apply small
  rcases hx with h|h
  · exact h
  · exact scope n (coverage x h (mem_closedBall_self hρ.le))

#print axioms native_metric_common_level
#print axioms native_metric_weak_limit
end
end SAQG.Sections.Gravity.ReggeInterpolation
