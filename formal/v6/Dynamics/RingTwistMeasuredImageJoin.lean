import Dynamics.RingPhysicalTwistRemainder
import Dynamics.RingNullPhaseAttach
import Dynamics.RingPairSupportCeiling

/-! The measured expansion coefficients belong to the literal §23
winding images, rather than to an independent response with the same tail. -/
noncomputable section
open MeasureTheory Set SAQG.Quantum ProbabilityTheory
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ring_resolved_response_abs_le_weight (l r : ℝ) (hr : 0 ≤ r) (w : ℕ)
    (q : ℝ×ResolvedPair) :
    ‖ringResolvedTwistResponse l w r q‖ ≤ ringResolvedTwistWeight l w q := by
  have h : 0 ≤ r*ringResolvedTwistRatio w q := by unfold ringResolvedTwistRatio; positivity
  have hn : 0 < 1+r*ringResolvedTwistRatio w q := by linarith
  have hW : 0 ≤ ringResolvedTwistWeight l w q := by unfold ringResolvedTwistWeight; positivity
  unfold ringResolvedTwistResponse
  rw [Real.norm_of_nonneg (mul_nonneg hW (div_nonneg h hn.le))]
  exact mul_le_of_le_one_right hW ((div_le_one hn).2 (by linarith))

theorem ring_measured_response_integrable (S : SpectralPort ι) (x a b l δ r : ℝ)
    (hδ : 0 < δ) (hl : 0 < l) (hr : 0 ≤ r) (w : ℕ) (hw : 0 < w)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    Integrable (ringResolvedTwistResponse l w r) (ringTime.prod (ringPhysicalPairMeasure S x a b)) := by
  have hi := ring_resolved_moments_integrable (ringPhysicalPairMeasure S x a b) l δ _
    hδ hl w 0 hw (ring_physical_pair_support_box S x a b δ hg)
  have hW : ringResolvedTwistWeight l w = ringResolvedMoment l w 0 := by
    funext q
    simpa only [pow_zero,mul_one] using ring_resolved_actual_power l w 0 q
  rw [← hW] at hi
  refine hi.mono' ?_ (Filter.Eventually.of_forall (ring_resolved_response_abs_le_weight l r hr w))
  unfold ringResolvedTwistResponse ringResolvedTwistWeight ringResolvedTwistRatio mixedWindingMass
  fun_prop

set_option maxHeartbeats 1700000 in
theorem ring_original_positive_winding_is_resolved (S : SpectralPort ι)
    (x a b θ l δ : ℝ) (h w : ℕ) (hh : 0 < h) (hw : 0 < w)
    (hδ : 0 < δ) (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2) :
    let r := (((h:ℕ):ℝ)^2)⁻¹
    (∫ q, ∫ t, ringPairImageTime (massSquaredMix q) θ l q.2 (h:ℤ) (w:ℤ) t
      ∂ringTime ∂ringPhysicalPairMeasure S x a b) =
    Real.cos ((w:ℝ)*θ)*(∫ z, ringResolvedTwistResponse l w r z
      ∂(ringTime.prod (ringPhysicalPairMeasure S x a b))) := by
  let r := (((h:ℕ):ℝ)^2)⁻¹
  let ν := ringPairBaseMeasure S x a b
  let μ := ringPhysicalPairMeasure S x a b
  have hri : Integrable (ringResolvedTwistResponse l w r) (ringTime.prod μ) :=
    ring_measured_response_integrable S x a b l δ r hδ hl (by positivity) w hw hg
  have hprod : μ = ν.prod parameterMeasure := ring_pair_fraction_product S x a b
  have := parameter_probability
  have hm (t : ℝ) (q : ℝ×ℝ) :
    ringEvenImageNull q.1 q.2 θ l (h:ℤ) (w:ℤ) t =
      Real.cos ((w:ℝ)*θ)*(∫ u, ringResolvedTwistResponse l w r (t,q,u) ∂parameterMeasure) := by
    have hw' : (w:ℤ) ≠ 0 := by exact_mod_cast hw.ne'
    have hh' : (h:ℤ) ≠ 0 := by exact_mod_cast hh.ne'
    have H := actual_winding_mass_filter q.1 q.2 t ((w:ℤ)*(h:ℤ)) (mul_ne_zero hw' hh')
    have hC : (((w:ℤ)*(h:ℤ):ℤ):ℝ)*(2*Real.pi) = (2*Real.pi*(w:ℝ))*(h:ℝ) := by
      push_cast
      ring
    simp only [hC] at H
    unfold ringEvenImageNull windingPairWeight
    simp only [mul_zero,add_zero,Int.cast_natCast]
    rw [hC,H]
    unfold ringResolvedTwistResponse ringResolvedTwistWeight ringRadius
    push_cast
    rw [show -(↑w*l)^2/(4*t) = -((↑w*l)^2/(4*t)) by ring]
    have hf (u : ℝ) :
        (r*ringResolvedTwistRatio w (t,q,u))/(1+r*ringResolvedTwistRatio w (t,q,u)) =
          (t*(q.2-q.1))^2 / ((t*(q.2-q.1))^2+(2*Real.pi*(w:ℝ)*(h:ℝ))^2) :=
      ring_resolved_actual_filter w h hw hh (t,q,u)
    simp_rw [hf]
    rw [show (∫ u in (0:ℝ)..1, Real.exp (-t * mixedWindingMass q.1 q.2 u)) =
        ∫ u, Real.exp (-t * mixedWindingMass q.1 q.2 u) ∂parameterMeasure by
      simp [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),parameterMeasure]]
    rw [show (fun u : ℝ =>
      Real.exp (-t * mixedWindingMass q.1 q.2 u)*Real.exp (-((↑w*l)^2/(4*t)))*
        ((t*(q.2-q.1))^2 / ((t*(q.2-q.1))^2+(2*Real.pi*(w:ℝ)*(h:ℝ))^2))) =
      fun u => (Real.exp (-((↑w*l)^2/(4*t))) *
        ((t*(q.2-q.1))^2 / ((t*(q.2-q.1))^2+(2*Real.pi*(w:ℝ)*(h:ℝ))^2))) *
          Real.exp (-t * mixedWindingMass q.1 q.2 u) by funext u; ring,
      integral_const_mul]
    ring
  let P := pointRingHeat δ δ hδ le_rfl
  let E := ringHeatEnvelope P
  let W := windingEnvelope P l (w:ℤ)
  have hEM : Measurable (fun qt : ℝ×(ℝ×ℝ) =>
      ringEvenImageNull qt.2.1 qt.2.2 θ l (h:ℤ) (w:ℤ) qt.1) := by
    have H : Measurable (fun p : (ℝ×(ℝ×ℝ))×ℝ =>
        ringResolvedTwistResponse l w r (p.1.1,p.1.2,p.2)) := by
      unfold ringResolvedTwistResponse ringResolvedTwistWeight ringResolvedTwistRatio mixedWindingMass
      fun_prop
    simp_rw [hm]
    exact measurable_const.mul
      (H.stronglyMeasurable.integral_prod_right' (ν:=parameterMeasure)).measurable
  have hb : Integrable (fun tq : ℝ×(ℝ×ℝ) => E tq.1*W) (ringTime.prod ν) :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr ((ringHeatEnvelope_int P).mul_const W)).comp_fst ν)
  have hi : Integrable (fun z : ℝ×(ℝ×ℝ) =>
      ringEvenImageNull z.2.1 z.2.2 θ l (h:ℤ) (w:ℤ) z.1) (ringTime.prod ν) := by
    refine hb.mono' hEM.aestronglyMeasurable ?_
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hEM.norm
      (by unfold E W ringHeatEnvelope; fun_prop))).2 ?_
    filter_upwards [ringTime_ae] with t ht
    filter_upwards [ring_pair_base_gap S x a b δ hg] with q hq
    exact ring_even_image_null_bound _ _ _ _ _ _ _ _ hδ hq.1 hq.2 hl ht
  change (∫ q, ∫ t, ringPairImageTime (massSquaredMix q) θ l q.2 (h:ℤ) (w:ℤ) t ∂ringTime ∂μ) =
    Real.cos ((w:ℝ)*θ)*(∫ z, ringResolvedTwistResponse l w r z ∂(ringTime.prod μ))
  rw [ring_original_null_winding_as_even_image S x a b θ l δ (h:ℤ) (w:ℤ) hδ hl hg]
  rw [← integral_integral_swap (μ:=ringTime) (ν:=ν)
      (f:=fun t (q : ℝ×ℝ) => ringEvenImageNull q.1 q.2 θ l (h:ℤ) (w:ℤ) t) hi,
      integral_prod _ hri,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hri.prod_right_ae] with t ht
  simp_rw [hm]
  rw [integral_const_mul]
  congr 1
  rw [hprod] at ht ⊢
  exact (integral_prod _ ht).symm

#print axioms ring_resolved_response_abs_le_weight
#print axioms ring_measured_response_integrable
#print axioms ring_original_positive_winding_is_resolved
end SAQG.Full.Dynamics
