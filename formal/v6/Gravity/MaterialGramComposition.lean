import Gravity.MaterialGramAcceleration
import Gravity.MaterialRaisedAcceleration

/-! Actual product-target chain rule through a parameterization.
It identifies the exact first and mixed two-plane chart jets used by the
Gram acceleration rows during a coordinate extension. -/
open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1200000

section
variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem path_deriv (x u : H) : HasDerivAt (straight x u) u 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
  change HasDerivAt (straight x u) (1 • u) 0 at h
  simpa only [one_smul] using h

private theorem mixed_coordinate_rate {X : H→E} {x u v : H}
    (hX : AnalyticAt ℝ X x) :
    HasDerivAt (fun t => fderiv ℝ X (straight x u t) v)
      (fderiv ℝ (fderiv ℝ X) x u v) 0 := by
  let ev : (H→L[ℝ]E)→L[ℝ]E := ContinuousLinearMap.applyₗ E (RingHom.id ℝ) v
  have hD := ev.hasFDerivAt.comp x hX.fderiv.differentiableAt.hasFDerivAt
  exact hD.comp_hasDerivAt_of_eq 0 (path_deriv x u) (by simp [straight])

private theorem scalar_hessian_formula {f : E→ℝ} {q u v : E} (hf : AnalyticAt ℝ f q) :
    fderiv ℝ (fun z => fderiv ℝ f z v) q u=fderiv ℝ (fderiv ℝ f) q u v := by
  let ev : (E→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) v
  have he := (ev.hasFDerivAt.comp q hf.fderiv.differentiableAt.hasFDerivAt).fderiv
  have h := congrArg (fun L : E→L[ℝ]ℝ => L u) he
  exact h

theorem target_velocity_chart_chain {F : E→Laboratory} {U C : E→M3} {X : H→E} {x : H}
    (hX : DifferentiableAt ℝ X x) (hF : ∀ i, DifferentiableAt ℝ (fun z=> F z i) (X x))
    (hU : DifferentiableAt ℝ U (X x)) (u : H) :
    targetVelocity (F∘X) (U∘X) (C∘X) u x=
      targetVelocity F U C (fderiv ℝ X x u) (X x) := by
  apply Prod.ext
  · funext i
    have hd := ((hF i).hasFDerivAt.comp x hX.hasFDerivAt).fderiv
    exact congrArg (fun D : H→L[ℝ]ℝ => D u) hd
  · have hd := (hU.hasFDerivAt.comp x hX.hasFDerivAt).fderiv
    have he := congrArg (fun D : H→L[ℝ]M3 => D u) hd
    exact congrArg (fun M : M3 => C (X x)*M) he

private theorem actual_coordinate_curve_through {W : E→M3} {X : H→E} {x u v : H}
    (hW : AnalyticAt ℝ W (X x)) (hX : AnalyticAt ℝ X x) :
    HasDerivAt (fun t => fderiv ℝ W (X (straight x u t)) (fderiv ℝ X (straight x u t) v))
      (fderiv ℝ (fderiv ℝ W) (X x) (fderiv ℝ X x u) (fderiv ℝ X x v)+
        fderiv ℝ W (X x) (fderiv ℝ (fderiv ℝ X) x u v)) 0 := by
  have hxs := hX.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (path_deriv x u) (by simp [straight])
  have hD := hW.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hxs
    (by simp [straight,Function.comp_apply])
  have hV := mixed_coordinate_rate (u:=u) (v:=v) hX
  have h := hD.clm_apply hV
  change HasDerivAt (fun t => fderiv ℝ W (X (straight x u t)) (fderiv ℝ X (straight x u t) v))
    (fderiv ℝ (fderiv ℝ W) (X x) (fderiv ℝ X x u) (fderiv ℝ X (straight x u 0) v)+
      fderiv ℝ W (X (straight x u 0)) (fderiv ℝ (fderiv ℝ X) x u v)) 0 at h
  have h0 : straight x u 0=x := by simp [straight]
  rw [h0] at h
  exact h

/-- The raised ambient second form of a composited field is the linear
image of the true coordinate Hessian plus the second form of the chart.
No Christoffel coefficients or higher source derivatives are presumed. -/
theorem secondForm_chart_chain {F : E→Laboratory} {U C : E→M3} {X : H→E} {x : H}
    (h : AnalyticFieldAt F U C (X x)) (hX : AnalyticAt ℝ X x) (u v : H) :
    secondForm (F∘X) (U∘X) (C∘X) u v x =
      targetVelocity F U C (fderiv ℝ (fderiv ℝ X) x u v) (X x)+
      secondForm F U C (fderiv ℝ X x u) (fderiv ℝ X x v) (X x) := by
  let dx := fderiv ℝ X x
  let d2x := fderiv ℝ (fderiv ℝ X) x u v
  have hxe := hX.eventually_analyticAt
  have hFe : ∀ᶠ q in 𝓝 x, AnalyticFieldAt F U C (X q) :=
    hX.continuousAt.tendsto.eventually h.eventually
  have he : targetVelocity (F∘X) (U∘X) (C∘X) v =ᶠ[𝓝 x]
      fun q => targetVelocity F U C (fderiv ℝ X q v) (X q) := by
    filter_upwards [hxe,hFe] with q hq hFq
    exact target_velocity_chart_chain hq.differentiableAt
      (fun i => (hFq.lab i).differentiableAt) hFq.compact.differentiableAt v
  have hud := target_velocity_chart_chain (C:=C) hX.differentiableAt
    (fun i => (h.lab i).differentiableAt) h.compact.differentiableAt u
  have hvd := he.eq_of_nhds
  have hs : Tendsto (straight x u) (𝓝 0) (𝓝 x) := by
    simpa [straight] using (path_deriv x u).continuousAt.tendsto
  have hXu := hX.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (path_deriv x u) (by simp [straight])
  have hXv := mixed_coordinate_rate (u:=u) (v:=v) hX
  apply Prod.ext
  · funext i
    have hFa := (h.lab i).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hXu (by simp [Function.comp_apply,straight])
    have hb := hFa.clm_apply hXv
    have h0 := (targetVelocity_analytic
      (fun k => (h.lab k).comp hX) (h.compact.comp hX) (h.inverse.comp hX) v).1 i
    have ha := h0.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 (path_deriv x u) (by simp [straight])
    have he' : (fun t => (targetVelocity (F∘X) (U∘X) (C∘X) v (straight x u t)).1 i)
        =ᶠ[𝓝 0] fun t => fderiv ℝ (fun z=>F z i) (X (straight x u t))
          (fderiv ℝ X (straight x u t) v) :=
      (hs.eventually he).mono fun _ eqv => congrArg (fun M : Tangent=>M.1 i) eqv
    have hQ := (ha.congr_of_eventuallyEq he'.symm).unique hb
    simp only [Function.comp_apply,straight,zero_smul,add_zero] at hQ
    change fderiv ℝ (fun q => (targetVelocity (F∘X) (U∘X) (C∘X) v q).1 i) x u =
      fderiv ℝ (fun z => F z i) (X x) d2x+
       fderiv ℝ (fun z => fderiv ℝ (fun w=>F w i) z (dx v)) (X x) (dx u)
    rw [scalar_hessian_formula (h.lab i)]
    exact hQ.trans (add_comm _ _)
  · have hUu := h.compact.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hXu (by simp [Function.comp_apply,straight])
    have hCu := h.inverse.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hXu (by simp [Function.comp_apply,straight])
    have hDv := actual_coordinate_curve_through (u:=u) (v:=v) h.compact hX
    have hInvU : ∀ᶠ t in 𝓝 0, C (X (straight x u t))*U (X (straight x u t))=1 :=
      (hX.continuousAt.tendsto.comp hs).eventually h.inverseOn
    have hInv0 : U (X (straight x u 0))*C (X (straight x u 0))=1 := by
      simp only [straight,zero_smul,add_zero]
      exact mul_eq_one_comm.mp h.inverseOn.self_of_nhds
    have hb := actual_left_log_rate hUu hCu hDv hInvU hInv0
    have h0 := (targetVelocity_analytic
      (fun k => (h.lab k).comp hX) (h.compact.comp hX) (h.inverse.comp hX) v).2
    have ha := h0.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 (path_deriv x u) (by simp [straight])
    have he' : (fun t => (targetVelocity (F∘X) (U∘X) (C∘X) v (straight x u t)).2)
        =ᶠ[𝓝 0] fun t => C (X (straight x u t))*
          fderiv ℝ U (X (straight x u t)) (fderiv ℝ X (straight x u t) v) :=
      (hs.eventually he).mono fun _ eqv => congrArg Prod.snd eqv
    have hQ := (ha.congr_of_eventuallyEq he'.symm).unique hb
    simp only [Function.comp_apply,straight,zero_smul,add_zero] at hQ
    have hMix := genuine_mixed_log_rate U C (X x) (dx u) (dx v)
      h.compact h.inverse h.inverseOn
    have hP (w w' : E) :
        fderiv ℝ (lieRate U C w') (X x) w = mixedLogRate U C w w' (X x) := by
      have ht : HasDerivAt (straight (X x) w) w 0 := path_deriv (X x) w
      have hd := (lieRate_analytic h.compact h.inverse w').differentiableAt.hasFDerivAt
      exact (hd.comp_hasDerivAt_of_eq 0 ht (by simp [straight])).deriv.symm
    change compactCovRate (lieRate (U∘X) (C∘X) u x) (lieRate (U∘X) (C∘X) v x)
      (fderiv ℝ (fun q => (targetVelocity (F∘X) (U∘X) (C∘X) v q).2) x u)=
      C (X x)*fderiv ℝ U (X x) d2x+
      compactCovRate (lieRate U C (dx u) (X x)) (lieRate U C (dx v) (X x))
        (fderiv ℝ (lieRate U C (dx v)) (X x) (dx u))
    have hu : lieRate (U∘X) (C∘X) u x=lieRate U C (dx u) (X x) := congrArg Prod.snd hud
    have hv : lieRate (U∘X) (C∘X) v x=lieRate U C (dx v) (X x) := congrArg Prod.snd hvd
    erw [hu,hv,hP,hMix,hQ]
    unfold compactCovRate lieRate directionalRate
    simp only [Matrix.mul_add]
    have cancel (a b c d : M3) : a+b-c+d=b+(a-c+d) := by abel
    exact cancel _ _ _ _

end
#print axioms secondForm_chart_chain
end
end SAQG.Sections.Gravity.MaterialGramConnection

