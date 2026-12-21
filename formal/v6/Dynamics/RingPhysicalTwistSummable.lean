import Dynamics.RingPhysicalTwistIntegrated

/-! Integrating the common Gaussian bound gives actual absolutely summable
nth proper-time moments across positive windings. -/
noncomputable section
open MeasureTheory Set
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance

theorem ring_resolved_actual_moments_summable (ν : Measure ResolvedPair) [IsFiniteMeasure ν]
    (l δ C : ℝ) (hδ : 0 < δ) (hl : 0 < l) (k : ℕ) (c : ℕ → ℝ)
    (hc : ∀ w, |c w| ≤ 1)
    (hν : ∀ᵐ q ∂ν, (q.2 ∈ Icc (0:ℝ) 1 ∧ δ ≤ q.1.1 ∧ δ ≤ q.1.2 ∧
      |q.1.2-q.1.1| ≤ C)) :
    Summable (fun w : ℕ => c (w+1)*(∫ q, ringResolvedMoment l (w+1) k q ∂(ringTime.prod ν))) := by
  let P := pointRingHeat δ δ hδ le_rfl
  let E := ringMomentEnvelopeTime δ (2*k)
  let J := ν.real univ * (C/(2*Real.pi))^(2*k) * (∫ t, E t ∂ringTime)
  let W := fun w : ℕ => windingEnvelope P l ((w+1:ℕ):ℤ)
  have hW : Summable W :=
    (windingEnvelope_summable P l hl).comp_injective
      (i:=fun w : ℕ => ((w+1:ℕ):ℤ)) (fun _ _ e => by exact Nat.add_right_cancel (Int.ofNat_inj.mp e))
  refine ((hW.mul_left J).of_nonneg_of_le
    (fun w => norm_nonneg (c (w+1)*_)) (fun w => ?_)).of_norm
  have hw : 0 < w+1 := Nat.succ_pos _
  let F := ringResolvedMoment l (w+1) k
  let H := fun q : ℝ × ResolvedPair => ((C/(2*Real.pi))^(2*k))*(E q.1*W w)
  have hE : Integrable E ringTime := ringMomentEnvelopeTime_integrable δ _ hδ
  have hB : Integrable H (ringTime.prod ν) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr
      ((hE.mul_const (W w)).const_mul ((C/(2*Real.pi))^(2*k)))).comp_fst ν)
  have hF := ring_resolved_moments_integrable ν l δ C hδ hl (w+1) k hw hν
  have hm : Measurable H := by unfold H E ringMomentEnvelopeTime; fun_prop
  have hle : ∀ᵐ q ∂(ringTime.prod ν), ‖F q‖ ≤ H q := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le
      (ring_resolved_moment_measurable l (w+1) k).norm hm)).2 ?_
    filter_upwards [ringTime_ae] with t ht
    filter_upwards [hν] with q hq
    exact ring_physical_twist_moment_envelope l q.1.1 q.1.2 q.2 t δ C (w+1) k hw ht hl hδ
      hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have hR : (∫ q, H q ∂(ringTime.prod ν)) = J*W w := by
    rw [integral_prod H hB]
    simp only [H,integral_const,smul_eq_mul,integral_const_mul,integral_mul_const]
    unfold J
    ring
  rw [norm_mul,Real.norm_eq_abs (c (w+1))]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans
    ((norm_integral_le_integral_norm F).trans ?_)
  exact (integral_mono_ae hF.norm hB hle).trans_eq hR

#print axioms ring_resolved_actual_moments_summable
end SAQG.Full.Dynamics
