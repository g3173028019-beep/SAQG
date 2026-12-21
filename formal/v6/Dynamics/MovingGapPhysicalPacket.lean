import Dynamics.MovingGapOscillatory
import Dynamics.MovingGapCharge

/-! A fixed turn coefficient saturated at x_* leaves a literal negative
interval on its low side, for the same measured one-port law in §21. -/
namespace SAQG.Full.Dynamics
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_pair_inertia_strictAnti (P : Support ℝ) (M a b δ : ℝ)
    (hM : 0<M) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ j ∈ P.levels, δ≤j.mass^2) :
    StrictAntiOn (fun t => M*guideWorkJ P t a b/(4*Real.pi)) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · intro x hx
    exact (actual_guide_positive_gap_derivative_exact P M x a b δ hx ha hb hd hg).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    obtain ⟨d,hn,hD⟩ := actual_guide_positive_gap_derivative P M x a b δ hM hx ha hb hd hg
    rw [hD.deriv]
    exact hn

theorem actual_saturated_pair_has_low_side_negative_interval (P : Support ℝ)
    (M a b δ x y : ℝ) (hM : 0<M) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ j ∈ P.levels, δ≤j.mass^2) (hy : 0<y) (hyx : y<x) :
    let F := fun t => M*guideWorkJ P t a b/(4*Real.pi)
    ∃ ε>0, ∀ᶠ t in 𝓝 y, t ∈ Ioo 0 x ∧ F x-F t≤ -ε := by
  intro F
  have e : F x < F y :=
    actual_pair_inertia_strictAnti P M a b δ hM ha hb hd hg hy (lt_trans hy hyx) hyx
  let ε := (F y-F x)/2
  have hε : 0<ε := half_pos (sub_pos.mpr e)
  refine ⟨ε,hε,?_⟩
  have hc : ContinuousAt F y :=
    (actual_guide_positive_gap_derivative_exact P M y a b δ hy ha hb hd hg).continuousAt
  have hm : F x+ε < F y := by dsimp [ε]; linarith
  filter_upwards [Ioo_mem_nhds hy hyx, hc.eventually (Ioi_mem_nhds hm)] with t ht hv
  exact ⟨ht, by linarith [show F x+ε<F t from hv]⟩

theorem actual_measured_negative_packet_unbounded (P : Support ℝ)
    (M a b δ τ ε : ℝ) (ha : 0<a) (hb : 0<b) (hd : 0<δ) (hε : 0<ε)
    (hg : ∀ j ∈ P.levels, δ≤j.mass^2)
    (μ η : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ → ℝ) (V : ℝ)
    (hx : ∀ᵐ x ∂μ, 0<x)
    (hneg : ∀ᵐ x ∂μ, τ-M*guideWorkJ P x a b/(4*Real.pi) ≤ -ε)
    (hu : Differentiable ℝ u) (hN : Integrable (fun q => (u q)^2) η)
    (hD : Integrable (fun q => (deriv u q)^2) η)
    (hunit : (∫ q, (u q)^2 ∂η) = 1) :
    let R := fun x => τ-M*guideWorkJ P x a b/(4*Real.pi)
    Tendsto (fun n : ℝ =>
      (∫ x, (∫ q, (R x)⁻¹*‖deriv (phasedCentre u n) q‖^2 ∂η) ∂μ)+V)
      atTop atBot := by
  intro R
  have hc : ContinuousOn R (Ioi 0) := by
    intro x ht
    have hR : ContinuousAt R x := continuousAt_const.sub
      (actual_guide_positive_gap_derivative_exact P M x a b δ ht ha hb hd hg).continuousAt
    exact hR.continuousWithinAt
  have hμ : μ.restrict (Ioi 0)=μ := Measure.restrict_eq_self_of_ae_mem hx
  have hm : AEStronglyMeasurable (fun x => (R x)⁻¹) μ := by
    have h := hc.aemeasurable (μ:=μ) measurableSet_Ioi
    rw [hμ] at h
    exact h.inv.aestronglyMeasurable
  have hi : Integrable (fun x => (R x)⁻¹) μ := by
    refine (integrable_const (ε⁻¹:ℝ)).mono' hm ?_
    filter_upwards [hneg] with x he
    have hn : R x ≤ -ε := he
    have hp : ε≤ -(R x) := by linarith
    rw [Real.norm_eq_abs, abs_of_neg (inv_lt_zero'.mpr (by linarith : R x < 0)), ← inv_neg]
    exact inv_anti₀ hε hp
  exact fixed_load_principal_kinetic_tendsTo_bot μ η R u V
    (hneg.mono fun x he => he.trans_lt (neg_neg_of_pos hε)) hi hu hN hD hunit

#print axioms actual_pair_inertia_strictAnti
#print axioms actual_saturated_pair_has_low_side_negative_interval
#print axioms actual_measured_negative_packet_unbounded
end
end SAQG.Full.Dynamics
