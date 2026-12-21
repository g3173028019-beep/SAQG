import Dynamics.RingFractionExchange
import Dynamics.RingPropagatingAtomicBounded

/-! The physical margin is uniform across the Feynman interval and
rectangular load exposure, allowing both exchanges with any of their
finite weighted spectral laws. -/
noncomputable section
open MeasureTheory Set SAQG.Causal
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance

theorem ring_propagating_measured_image_exchange {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (m u : X → ℝ) (θ l δ : ℝ) (h : ℤ)
    (hδ : 0 < δ) (hl : 0 < l) (hm : Measurable m) (hu : Measurable u)
    (hg : ∀ᵐ x ∂μ, δ ≤ m x) :
    (∑' n : ℤ, ∫ x, (2/l)*(Real.pi/2) *
      (((m x)+(ringMomentum θ l n+u x*probeMomentum l h)^2)^(3/2:ℝ))⁻¹ ∂μ) =
    ∑' w : ℤ, ∫ x, ∫ t, ringPairImageTime (m x) θ l (u x) h w t ∂ringTime ∂μ := by
  let P := pointRingHeat δ δ hδ le_rfl
  let E := ∫ t, ringHeatEnvelope P t ∂ringTime
  let B := fun w : ℤ => windingEnvelope P l w
  let C := E * ∑' w, B w
  let A := fun n x => ∫ t, ringPairDirectTime (m x) θ l (u x) h n t ∂ringTime
  let J := fun w x => ∫ t, ringPairImageTime (m x) θ l (u x) h w t ∂ringTime
  have he (n : ℤ) : (∫ x, (2/l)*(Real.pi/2) *
      (((m x)+(ringMomentum θ l n+u x*probeMomentum l h)^2)^(3/2:ℝ))⁻¹ ∂μ) =
      ∫ x, A n x ∂μ := by
    apply integral_congr_ae
    exact hg.mono (fun x hx => (ringPairDirect_time_exact (m x) θ l (u x) h n (hδ.trans_le hx)).symm)
  have haM (n : ℤ) : AEStronglyMeasurable (A n) μ := by
    have H : Measurable (fun q : X×ℝ => ringPairDirectTime (m q.1) θ l (u q.1) h n q.2) := by
      unfold ringPairDirectTime
      fun_prop
    exact H.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hjM (w : ℤ) : AEStronglyMeasurable (J w) μ := by
    have H : Measurable (fun q : X×ℝ => ringPairImageTime (m q.1) θ l (u q.1) h w q.2) := by
      unfold ringPairImageTime ringRadius
      fun_prop
    exact H.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have ha0 : ∀ᵐ x ∂μ, ∀ n, 0 ≤ A n x := Filter.Eventually.of_forall (fun x n => by
    apply integral_nonneg
    intro t
    unfold ringPairDirectTime
    positivity)
  have haS : ∀ᵐ x ∂μ, Summable (fun n => A n x) ∧ (∑' n, A n x) ≤ C := by
    filter_upwards [hg] with x hx
    have H := RingBounded.ringPairTime_uncut_with_bounds (m x) θ l (u x) δ h hδ hx hl
    exact ⟨H.1,H.2.1⟩
  have hJB (w : ℤ) : ∀ᵐ x ∂μ, ‖J w x‖ ≤ E*B w := by
    filter_upwards [hg] with x hx
    exact (RingBounded.ringPairTime_uncut_with_bounds (m x) θ l (u x) δ h hδ hx hl).2.2.1 w
  have hjI (w : ℤ) : Integrable (J w) μ :=
    (integrable_const (E*B w)).mono' (hjM w) (hJB w)
  have hJS : Summable (fun w => ∫ x, ‖J w x‖ ∂μ) := by
    have HS : Summable (fun w => (μ.real Set.univ)*(E*B w)) :=
      ((windingEnvelope_summable P l hl).mul_left E).mul_left (μ.real Set.univ)
    apply HS.of_nonneg_of_le (fun w => integral_nonneg (fun _ => norm_nonneg _))
    intro w
    refine (integral_mono_ae (hjI w).norm (integrable_const _) (hJB w)).trans_eq ?_
    simp
  simp_rw [he]
  change (∑' n, ∫ x, A n x ∂μ) = ∑' w, ∫ x, J w x ∂μ
  rw [ring_positive_exchange μ A (fun _ => C) (integrable_const C) haM ha0 haS,
    integral_tsum_of_summable_integral_norm hjI hJS]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  exact ringPairTime_uncut (m x) θ l (u x) δ h hδ hx hl

#print axioms ring_propagating_measured_image_exchange
end SAQG.Full.Dynamics
