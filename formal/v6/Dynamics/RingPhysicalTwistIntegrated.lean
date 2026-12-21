import Dynamics.RingPhysicalTwistMoments
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrate the actual winding moment on the proper-time × measured
resolved ordered pair. The proper-time moment dominates simultaneously
every winding with a summable factor. -/
noncomputable section
open MeasureTheory Set
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance

def ringResolvedMoment (l : ℝ) (w k : ℕ) (q : ℝ × ResolvedPair) : ℝ :=
  ringPhysicalTwistMoment l q.2.1.1 q.2.1.2 q.2.2 q.1 w k

def ringResolvedMomentEnvelope (l δ C : ℝ) (hδ : 0 < δ) (w k : ℕ) (t : ℝ) : ℝ :=
  (C/(2*Real.pi))^(2*k) * (ringMomentEnvelopeTime δ (2*k) t *
    windingEnvelope (pointRingHeat δ δ hδ le_rfl) l (w:ℤ))

theorem ring_resolved_moment_measurable (l : ℝ) (w k : ℕ) :
    Measurable (ringResolvedMoment l w k) := by
  unfold ringResolvedMoment ringPhysicalTwistMoment ringTrialWindingMoment mixedWindingMass
  fun_prop

theorem ring_resolved_moments_integrable (ν : Measure ResolvedPair) [IsFiniteMeasure ν]
    (l δ C : ℝ) (hδ : 0 < δ) (hl : 0 < l) (w k : ℕ) (hw : 0 < w)
    (hν : ∀ᵐ q ∂ν, (q.2 ∈ Icc (0:ℝ) 1 ∧ δ ≤ q.1.1 ∧ δ ≤ q.1.2 ∧
      |q.1.2-q.1.1| ≤ C)) :
    Integrable (ringResolvedMoment l w k) (ringTime.prod ν) := by
  let E := ringResolvedMomentEnvelope l δ C hδ w k
  have hE : Integrable E ringTime := ((ringMomentEnvelopeTime_integrable δ (2*k) hδ).mul_const _).const_mul _
  have hB : Integrable (fun q : ℝ × ResolvedPair => E q.1) (ringTime.prod ν) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hE).comp_fst ν)
  refine hB.mono' (ring_resolved_moment_measurable l w k).aestronglyMeasurable ?_
  have hEM : Measurable E := by unfold E ringResolvedMomentEnvelope ringMomentEnvelopeTime; fun_prop
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le
    ((ring_resolved_moment_measurable l w k).norm) (hEM.comp measurable_fst))).2 ?_
  filter_upwards [ringTime_ae] with t ht
  filter_upwards [hν] with q hq
  exact ring_physical_twist_moment_envelope l q.1.1 q.1.2 q.2 t δ C w k hw ht hl hδ
    hq.1 hq.2.1 hq.2.2.1 hq.2.2.2

theorem ring_resolved_moment_order (ν : Measure ResolvedPair) [IsFiniteMeasure ν]
    (l δ C : ℝ) (hδ : 0 < δ) (hl : 0 < l) (w₀ w k : ℕ)
    (hw₀ : 0 < w₀) (hw : w₀ ≤ w)
    (hν : ∀ᵐ q ∂ν, (q.2 ∈ Icc (0:ℝ) 1 ∧ δ ≤ q.1.1 ∧ δ ≤ q.1.2 ∧
      |q.1.2-q.1.1| ≤ C)) :
    (∫ q, ringResolvedMoment l w k q ∂(ringTime.prod ν)) ≤
    ((w₀:ℝ)/(w:ℝ))^(2*k) * ∫ q, ringResolvedMoment l w₀ k q ∂(ringTime.prod ν) := by
  have h₀ := ring_resolved_moments_integrable ν l δ C hδ hl w₀ k hw₀ hν
  have hi := ring_resolved_moments_integrable ν l δ C hδ hl w k (hw₀.trans_le hw) hν
  rw [← integral_const_mul]
  refine integral_mono_ae hi (h₀.const_mul _) ?_
  have hM := ring_resolved_moment_measurable
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le
    (hM l w k) (measurable_const.mul (hM l w₀ k)))).2 ?_
  filter_upwards [ringTime_ae] with t ht
  exact Filter.Eventually.of_forall fun q => ring_physical_twist_pointwise_order _ _ _ _ _ _ _ _ hw₀ hw ht

theorem ring_resolved_moment_positive (ν : Measure ResolvedPair) [IsFiniteMeasure ν]
    (l δ C : ℝ) (hδ : 0 < δ) (hl : 0 < l) (w k : ℕ) (hw : 0 < w)
    (hν : ∀ᵐ q ∂ν, (q.2 ∈ Icc (0:ℝ) 1 ∧ δ ≤ q.1.1 ∧ δ ≤ q.1.2 ∧
      |q.1.2-q.1.1| ≤ C))
    (hne : ν {q : ResolvedPair | q.1.1 ≠ q.1.2} ≠ 0) :
    0 < ∫ q, ringResolvedMoment l w k q ∂(ringTime.prod ν) := by
  have hi := ring_resolved_moments_integrable ν l δ C hδ hl w k hw hν
  have hnn (q : ℝ × ResolvedPair) : 0 ≤ ringResolvedMoment l w k q :=
    ring_physical_twist_moment_nonneg _ _ _ _ _ _ _
  rw [integral_pos_iff_support_of_nonneg hnn hi]
  let A := Ioc (0:ℝ) 1
  let B := {q : ResolvedPair | q.1.1 ≠ q.1.2}
  have hS : A ×ˢ B ⊆ Function.support (ringResolvedMoment l w k) := by
    intro q hq
    exact (ring_physical_twist_moment_pos _ _ _ _ _ _ _ hw hq.1.1 hq.2).ne'
  have hA : ringTime A = 1 := by
    unfold ringTime A
    rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr]
    · simp
    · exact fun t ht => ht.1
  have hP : 0 < (ringTime.prod ν) (A ×ˢ B) := by
    rw [Measure.prod_prod,hA,one_mul]
    exact pos_iff_ne_zero.mpr hne
  exact hP.trans_le (measure_mono hS)

#print axioms ring_resolved_moments_integrable
#print axioms ring_resolved_moment_order
#print axioms ring_resolved_moment_positive
end SAQG.Full.Dynamics
