import Mixed8
import S08Final

/-! §8.5. Mixed derivatives of the registered action with no prescribed
history, estimates, or choices of chart tolerances. Each physical level
is evaluated at its original index, even if the three one-parameter
slices have different admissible starting levels. -/
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled GeodesicBVP RegisteredHingeArea Mixed8
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 850
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
  [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)]
  [∀ n,Fintype (T n)] [∀ n,Fintype (E n)]
  [∀ n,Fintype (H n)] [∀ n,DecidableEq (H n)]
variable {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev MetricSlot := Coord → EdgeMetric Coord

def fieldSlice (g : MetricSlot) : ℝ × Coord → EdgeMetric Coord := fun w => g w.2

def scalarRead (φ : Coord → ℝ) (g : MetricSlot) : ℝ := nativeContinuumAction (fieldSlice g) φ 0

/-- A total selector of a partial readout is used ONLY on its physical
domain. No prediction is made where there is no admissible short edge.
The theorem below proves eventual readability on a time neighborhood
and agreement with *every* other registered readout there. -/
def meshRead (R : PhysicalFiniteRefinement Q T E H)
    (z : ∀ n,H n → Ref 2) (φ : Coord → ℝ) (n : ℕ) (g : MetricSlot) : ℝ :=
  Classical.epsilon (RegisteredActionRead R z φ n g (fun x => nativeLeviCivita (fieldSlice g) (0,x)))

omit [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (T n)] [∀ n,Fintype (E n)]
  [∀ n,DecidableEq (H n)] in
theorem mesh_agrees (z : ∀ n,H n → Ref 2) (φ : Coord → ℝ) (n : ℕ) (g : MetricSlot)
    (v : ℝ) (h : RegisteredActionRead R z φ n g (fun x => nativeLeviCivita (fieldSlice g) (0,x)) v) :
    meshRead R z φ n g = v :=
  (Classical.epsilon_spec ⟨v,h⟩).unique h

def lineMetric (L : P → MetricSlot) (p w : P) : ℝ × Coord → EdgeMetric Coord :=
  fun s => L (ray p w s.1) s.2

def smoothLine (g : ℝ × Coord → EdgeMetric Coord) : Prop :=
  ContDiff ℝ 6 g ∧ (∀ x, SymEdge (g x)) ∧ (∀ x, (frozenCovectorMatrix (g x)).det ≠ 0)

def polar (f : P → ℝ) (p u v : P) := (Q₂ f p (u+v) - Q₂ f p u - Q₂ f p v)/2

omit [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (T n)] [∀ n,Fintype (E n)]
  [∀ n,DecidableEq (H n)] in
theorem mesh_tail_germ (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (k : ℕ)
    (G : PhysicalGeodesicHistory (R.actualTail k))
    (L : P → MetricSlot) (p w : P) (τ : ℝ) (tp : 0 < τ)
    (agree : ∀ t, |t|≤τ → ∀ x, G.g (t,x) = lineMetric L p w (t,x) ∧
        G.Γ (t,x) = nativeLeviCivita (lineMetric L p w) (t,x)) (n : ℕ) :
    (meshRead R z φ (n+k) ∘ L) ∘ ray p w =ᶠ[𝓝 (0:ℝ)]
      G.sampledAction φ (fun m=>z (m+k)) n := by
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos tp) tp] with t ht
  have e := agree t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)
  have a := history_registered_action_read z φ k G n t
  rw [funext fun x => (e x).1, funext fun x => (e x).2] at a
  exact mesh_agrees z φ (n+k) (L (ray p w t)) _ a

private theorem jet_agrees {f g : ℝ → ℝ} (e : f =ᶠ[𝓝 0] g) :
    iteratedDeriv 2 f 0 = iteratedDeriv 2 g 0 := by
  rw [show 2=1+1 from rfl,iteratedDeriv_succ',iteratedDeriv_one,
      iteratedDeriv_succ',iteratedDeriv_one,e.deriv.deriv.eq_of_nhds]

theorem native_mesh_diagonal
    (C : ℝ) (Cp : 0 < C) (S : UniformCausalShape R)
    (shape : ∀ n q, ‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖ ≤ C)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a : ℕ→ℝ) (a0 : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0)) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (φ : Coord→ℝ) (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (inside : InteriorConformingTail R φ) :
    ∃ ε>0, ∀ (L : P → MetricSlot) (p w : P),
      smoothLine (lineMetric L p w) → (∀ x∈U,‖L p x-flatPairContinuous‖<ε) →
      Tendsto (fun n => Q₂ (meshRead R z φ n ∘ L) p w) atTop
        (𝓝 (Q₂ (scalarRead φ ∘ L) p w)) := by
  obtain ⟨ε,hε,run⟩ := native_metric_weak_limit C Cp S shape z hz U hU scope
  refine ⟨ε,hε,?_⟩
  intro L p w sm near
  have small : ∀ x∈U,‖lineMetric L p w (0,x)-flatPairContinuous‖<ε := by
    simpa only [lineMetric,ray_zero] using near
  obtain ⟨k,G,τ,ht,agree,_,_,sec⟩ :=
    run (lineMetric L p w) φ a a0 vanish hs smooth compact sm.1 sm.2.1 sm.2.2 inside small
  apply (tendsto_add_atTop_iff_nat k).mp
  apply sec.congr'
  exact Eventually.of_forall fun n => (jet_agrees (mesh_tail_germ z φ k G L p w τ ht agree n)).symm


/-- The three actual readings. Only smooth one-parameter families
are needed to conclude convergence of this polarization. -/
theorem native_metric_polarized_limit
    (C : ℝ) (Cp : 0 < C) (S : UniformCausalShape R)
    (shape : ∀ n q, ‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖ ≤ C)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a : ℕ→ℝ) (a0 : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0)) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (φ : Coord→ℝ) (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (inside : InteriorConformingTail R φ) :
    ∃ ε>0, ∀ (L : P → MetricSlot) (p u v : P),
      (∀ w ∈ ({u,v,u+v} : Set P), smoothLine (lineMetric L p w)) →
      (∀ x∈U,‖L p x-flatPairContinuous‖<ε) →
      Tendsto (fun n => polar (meshRead R z φ n ∘ L) p u v) atTop
        (𝓝 (polar (scalarRead φ ∘ L) p u v)) := by
  obtain ⟨ε,hε,d⟩ := native_mesh_diagonal (P:=P) C Cp S shape z hz U hU scope
    a a0 vanish hs φ smooth compact inside
  refine ⟨ε,hε,?_⟩
  intro L p u v h near
  exact (((d L p (u+v) (h _ (by simp)) near).sub
    (d L p u (h _ (by simp)) near)).sub (d L p v (h _ (by simp)) near)).div_const 2

/-- Joint C² regularity identifies the measured polarization with a
mixed Fréchet derivative. It is required only eventually on the mesh. -/
theorem native_metric_mixed_limit
    (C : ℝ) (Cp : 0 < C) (S : UniformCausalShape R)
    (shape : ∀ n q, ‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖ ≤ C)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a : ℕ→ℝ) (a0 : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0)) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (φ : Coord→ℝ) (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (inside : InteriorConformingTail R φ) :
    ∃ ε>0, ∀ (L : P → MetricSlot) (p u v : P),
      (∀ w ∈ ({u,v,u+v} : Set P), smoothLine (lineMetric L p w)) →
      (∀ x∈U,‖L p x-flatPairContinuous‖<ε) →
      (∀ᶠ n in atTop, ContDiffAt ℝ 2 (meshRead R z φ n ∘ L) p) →
      ContDiffAt ℝ 2 (scalarRead φ ∘ L) p →
      Tendsto (fun n => H₂ (meshRead R z φ n ∘ L) p u v) atTop
        (𝓝 (H₂ (scalarRead φ ∘ L) p u v)) := by
  obtain ⟨ε,hε,d⟩ := native_mesh_diagonal (P:=P) C Cp S shape z hz U hU scope
    a a0 vanish hs φ smooth compact inside
  refine ⟨ε,hε,?_⟩
  intro L p u v h near hs' hi
  exact mixed_limit hs' hi (fun w hw => d L p w (h w hw) near)

/-- The measured coframe Hessian, including the term multiplying the
off-shell first derivative of the continuum action. -/
theorem native_coframe_mixed_limit
    (C : ℝ) (Cp : 0 < C) (S : UniformCausalShape R)
    (shape : ∀ n q, ‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖ ≤ C)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a : ℕ→ℝ) (a0 : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0)) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (φ : Coord→ℝ) (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (inside : InteriorConformingTail R φ) :
    ∃ ε>0, ∀ (B : P →L[ℝ] P →L[ℝ] W) (L : W → MetricSlot) (p u v : P),
      (∀ w ∈ ({u,v,u+v} : Set P), smoothLine (lineMetric (L ∘ Mixed8.metric B) p w)) →
      (∀ x∈U,‖L (Mixed8.metric B p) x-flatPairContinuous‖<ε) →
      (∀ᶠ n in atTop, ContDiffAt ℝ 2 (meshRead R z φ n ∘ L) (Mixed8.metric B p)) →
      ContDiffAt ℝ 2 (scalarRead φ ∘ L) (Mixed8.metric B p) →
      Tendsto (fun n => H₂ ((meshRead R z φ n ∘ L) ∘ Mixed8.metric B) p u v) atTop
        (𝓝 (H₂ (scalarRead φ ∘ L) (Mixed8.metric B p) (B p u + B u p) (B p v + B v p) +
          fderiv ℝ (scalarRead φ ∘ L) (Mixed8.metric B p) (B u v + B v u))) := by
  obtain ⟨ε,hε,d⟩ := native_metric_mixed_limit (P:=P) C Cp S shape z hz U hU scope
    a a0 vanish hs φ smooth compact inside
  refine ⟨ε,hε,?_⟩
  intro B L p u v h near hS hI
  rw [← coframe_chain B hI]
  exact d (L ∘ Mixed8.metric B) p u v h near
    (hS.mono fun _ hf => hf.comp p (metric_smooth B).contDiffAt)
    (hI.comp p (metric_smooth B).contDiffAt)

#print axioms mesh_agrees
#print axioms native_mesh_diagonal
#print axioms native_metric_polarized_limit
#print axioms native_metric_mixed_limit
#print axioms native_coframe_mixed_limit
end
end SAQG.Sections.Gravity.ReggeInterpolation
