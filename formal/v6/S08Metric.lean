import S08TailShape

/-! §8.5 from the metric. Fix a geometric tolerance before choosing the
metric or refinement tail. Construct the actual short-edge history, then
evaluate the weak action and its first two derivatives on the original,
unclipped metric near the observation time. -/
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled GeodesicBVP RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option synthInstance.maxSize 1000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def nativeContinuumAction (g : ℝ×Coord→EdgeMetric Coord) (φ : Coord→ℝ) (t : ℝ) : ℝ :=
  ∫ x,φ x*actualSmoothCoordinateCurvatureDensity (fun y i j=>g (t,y) (axis i) (axis j)) x

theorem continuum_on_native_interval
    (G : PhysicalGeodesicHistory R) (g : ℝ×Coord→EdgeMetric Coord) (φ : Coord→ℝ)
    (t : ℝ) (agree : ∀ x,G.g (t,x)=g (t,x)) :
    actualTestedContinuumAction G φ t=nativeContinuumAction g φ t := by
  have e : historyCoordinateComponents G t=(fun y i j=>g (t,y) (axis i) (axis j)) := by
    funext x i j
    unfold historyCoordinateComponents
    rw [agree]
  rw [actualTestedContinuumAction,nativeContinuumAction,e]

variable [fq : ∀ n,Fintype (Q n)] [dq : ∀ n,DecidableEq (Q n)]
  [ft : ∀ n,Fintype (T n)] [fe : ∀ n,Fintype (E n)]
  [fh : ∀ n,Fintype (H n)] [dh : ∀ n,DecidableEq (H n)]

theorem native_local_tail_variations
    (C : ℝ) (Cp : 0<C) (S : UniformCausalShape R) (signed : NativeSignedMesh R)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U) :
    ∃ ε>0, ∀ (k : ℕ) (G : PhysicalGeodesicHistory (R.actualTail k)) (φ : Coord→ℝ) (a : ℕ→ℝ),
      (∀ n,0≤a n) → Tendsto a atTop (𝓝 0) → (∀ n q,(R.cell n q).S.h≤a n) →
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ContDiff ℝ 6 G.g →
      (∀ p,(frozenCovectorMatrix (G.g p)).det≠0) → InteriorConformingTail R φ →
      (∀ x∈U ∪ tsupport φ,‖G.g (0,x)-flatPairContinuous‖<ε) →
      ∃ τ>0,
      (∀ t,|t|≤τ→Tendsto (fun n=>G.sampledAction φ (fun m=>z (m+k)) n t)
        atTop (𝓝 (actualTestedContinuumAction G φ t))) ∧
      Tendsto (fun n=>iteratedDeriv 1 (G.sampledAction φ (fun m=>z (m+k)) n) 0)
        atTop (𝓝 (iteratedDeriv 1 (actualTestedContinuumAction G φ) 0)) ∧
      Tendsto (fun n=>iteratedDeriv 2 (G.sampledAction φ (fun m=>z (m+k)) n) 0)
        atTop (𝓝 (iteratedDeriv 2 (actualTestedContinuumAction G φ) 0)) := by
  obtain ⟨κ,kp,D,D0,fitBranch⟩ := native_registered_tail_shape signed z hz C Cp S shape U hU scope
  obtain ⟨η,ηp,assemble⟩ := automatic_fitted_tail_uniform C Cp S shape
  let tol := min η (1/2)
  have tp : 0<tol := lt_min ηp (by norm_num)
  obtain ⟨b,bp,frames⟩ := native_metric_frame_radius tol tp (min_le_right _ _)
  let ε := min κ b
  refine ⟨ε,lt_min kp bp,?_⟩
  intro k G φ a a0 vanish hs smooth compact g6 nd interior small
  have c : Continuous (fun p => ‖G.g p-flatPairContinuous‖) := by
    have H := g6.continuous.dist (continuous_const (y:=flatPairContinuous))
    simpa only [dist_eq_norm] using H
  let O := {p | ‖G.g p-flatPairContinuous‖<ε}
  have op : IsOpen O := isOpen_lt c continuous_const
  obtain ⟨T₀,Tp,near⟩ := zero_scale_open_strip (hU.union compact) op small
  let τ := T₀/2
  have τp : 0<τ := half_pos Tp
  have sub : τ<T₀ := half_lt_self Tp
  have g5 : ContDiff ℝ 5 G.g := g6.of_le (by decide)
  have Γ5 : ContDiff ℝ 5 G.Γ :=
    actual_physical_Koszul_connection_C5 G.g G.Γ g6 nd G.connection_koszul
  let z' := fun n=>z (n+k)
  let a' := fun n=>a (n+k)
  have v' : Tendsto a' atTop (𝓝 0) := vanish.comp (tendsto_add_atTop_nat k)
  have localFit := assemble k G z' φ τ τp U hU (fun n=>scope (n+k)) a'
    (fun n=>a0 (n+k)) v' (fun n=>hs (n+k)) compact g5 Γ5 (fun n=>hz (n+k))
    (interior.actualTail k) tol tp.le (min_le_left _ _)
  obtain ⟨⟨K⟩,frozen⟩ := fitBranch k G T₀ (fun t ht x hx =>
    (le_of_lt (show ‖G.g (t,x)-flatPairContinuous‖<ε from near t ht x (Or.inl hx))).trans
      (min_le_left _ _))
  have center (t : ℝ) (ht : t∈Icc (-T₀) T₀) (x : Coord) (hx : x∈tsupport φ) :=
    frames (G.g (t,x)) ((show ‖G.g (t,x)-flatPairContinuous‖<ε from near t ht x (Or.inr hx)).trans_le
      (min_le_right _ _)) (G.metric_symm _)
  obtain ⟨M,hM⟩ := hU.bddAbove_image smooth.continuous.abs.continuousOn
  have test (n : ℕ) (h : H n) : |φ (R.hingeSample z n h)|≤max M 0 :=
    (hM (mem_image_of_mem _ (native_anchor_mem z hz U scope n h))).trans (le_max_left _ _)
  refine ⟨τ,τp,native_weak_and_two_variations G z' φ τ C (max M 0) tol τp Cp.le
    (le_max_right _ _) tp.le (fun n=>shape (n+k)) (fun n=>test (n+k)) U hU
    (fun n=>scope (n+k)) a' (fun n=>a0 (n+k)) v' (fun n=>hs (n+k)) smooth compact g6 nd
    (fun t ht x hx=>(center t (abs_le.mp (ht.trans sub.le)) x hx).2)
    localFit (fun n=>hz (n+k)) T₀ D D0 sub K S.maxStar (fun n=>S.star_bound (n+k)) frozen ?_⟩
  intro t ht x hx
  exact (center t (Ioo_subset_Icc_self ht) x hx).1

/-- The input consists of mesh geometry, a symmetric nondegenerate C⁶
metric, and a compact interior test. The output supplies the physical
history on the actual tail, coincidence with the original metric and
its unique Levi-Civita connection, and all three tested limits. -/
theorem native_metric_to_weak_and_two_variations
    (C : ℝ) (Cp : 0<C) (S : UniformCausalShape R) (signed : NativeSignedMesh R)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U) :
    ∃ ε>0, ∀ (g : ℝ×Coord→EdgeMetric Coord) (φ : Coord→ℝ) (a : ℕ→ℝ),
      (∀ n,0≤a n) → Tendsto a atTop (𝓝 0) → (∀ n q,(R.cell n q).S.h≤a n) →
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ContDiff ℝ 6 g → (∀ p,SymEdge (g p)) →
      (∀ p,(frozenCovectorMatrix (g p)).det≠0) → InteriorConformingTail R φ →
      (∀ x∈U ∪ tsupport φ,‖g (0,x)-flatPairContinuous‖<ε) →
      ∃ k : ℕ, ∃ G : PhysicalGeodesicHistory (R.actualTail k), ∃ τ>0,
      (∀ t,|t|≤τ→∀ x,G.g (t,x)=g (t,x) ∧ G.Γ (t,x)=nativeLeviCivita g (t,x)) ∧
      (∀ t,|t|≤τ→Tendsto (fun n=>G.sampledAction φ (fun m=>z (m+k)) n t)
        atTop (𝓝 (nativeContinuumAction g φ t))) ∧
      Tendsto (fun n=>iteratedDeriv 1 (G.sampledAction φ (fun m=>z (m+k)) n) 0)
        atTop (𝓝 (iteratedDeriv 1 (nativeContinuumAction g φ) 0)) ∧
      Tendsto (fun n=>iteratedDeriv 2 (G.sampledAction φ (fun m=>z (m+k)) n) 0)
        atTop (𝓝 (iteratedDeriv 2 (nativeContinuumAction g φ) 0)) := by
  obtain ⟨ε,ep,limit⟩ := native_local_tail_variations C Cp S signed shape z hz U hU scope
  refine ⟨ε,ep,?_⟩
  intro g φ a a0 vanish hs smooth compact g6 sym nd interior small
  obtain ⟨k,G,G6,Gnd,agree⟩ := native_fine_tail_history signed g (nativeLeviCivita g)
    sym (nativeLeviCivita_koszul g nd) g6 nd U hU scope a vanish hs 1 zero_lt_one
  have near (x : Coord) (hx : x∈U ∪ tsupport φ) : ‖G.g (0,x)-flatPairContinuous‖<ε := by
    rw [(agree 0 (by norm_num) x).1]
    exact small x hx
  obtain ⟨τ,tp,w,f,s⟩ := limit k G φ a a0 vanish hs smooth compact G6 Gnd interior near
  have bulk (t : ℝ) (ht : |t|≤1) : actualTestedContinuumAction G φ t=nativeContinuumAction g φ t :=
    continuum_on_native_interval G g φ t (fun x=>(agree t ht x).1)
  have germ : actualTestedContinuumAction G φ=ᶠ[𝓝 0] nativeContinuumAction g φ := by
    filter_upwards [ball_mem_nhds (0:ℝ) zero_lt_one] with t ht
    exact bulk t (by simpa only [Real.norm_eq_abs] using (mem_ball_zero_iff.mp ht).le)
  refine ⟨k,G,min τ 1,lt_min tp zero_lt_one,
    fun t ht=>agree t (ht.trans (min_le_right _ _)),?_,?_,?_⟩
  · intro t ht
    rw [←bulk t (ht.trans (min_le_right _ _))]
    exact w t (ht.trans (min_le_left _ _))
  · rwa [←germ.iteratedDeriv_eq 1]
  · rwa [←germ.iteratedDeriv_eq 2]

#print axioms continuum_on_native_interval
#print axioms native_local_tail_variations
#print axioms native_metric_to_weak_and_two_variations
end
end SAQG.Sections.Gravity.ReggeInterpolation
