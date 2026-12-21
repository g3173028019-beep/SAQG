import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Compact proper-time variational calculus for the actual affine
radicand. Isolated real scalar proof of uniform timelike regularity,
integral differentiation and the local mass coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set MeasureTheory Filter
open scoped Topology
namespace SAQG.Foundation

theorem compactProperTimeAffine_integral_variation (R J M : ℝ → ℝ)
    (hR : Continuous R) (hJ : Continuous J) (hM : Continuous M)
    (S : Set ℝ) (hS : IsCompact S) (hReg : ∀ p ∈ S, 0 < R p) :
    HasDerivAt (fun t : ℝ => ∫ p in S, (-M p)*Real.sqrt (R p-t*J p))
      (∫ p in S, M p/(2*Real.sqrt (R p))*J p) 0 := by
  let μ : Measure ℝ := volume.restrict S
  let D (z : ℝ × ℝ) := R z.2-z.1*J z.2
  let F (t p : ℝ) := (-M p)*Real.sqrt (D (t,p))
  let F' (t p : ℝ) := M p/(2*Real.sqrt (D (t,p)))*J p
  have hD : Continuous D :=
    (hR.comp continuous_snd).sub (continuous_fst.mul (hJ.comp continuous_snd))
  have h0 (p : ℝ) : D (0,p) = R p := by simp [D]
  have hNear : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), ∀ p ∈ S, 0 < D (t,p) := by
    apply hS.eventually_forall_of_forall_eventually
    intro p hp
    apply (isOpen_lt continuous_const hD).mem_nhds
    change 0 < D (0,p)
    rw [h0]
    exact hReg p hp
  obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhds_iff.mp hNear
  have hhalf : 0 < δ/2 := by positivity
  let K := Metric.closedBall (0:ℝ) (δ/2) ×ˢ S
  have hK : IsCompact K := (isCompact_closedBall (0:ℝ) (δ/2)).prod hS
  have hRegK (z : ℝ × ℝ) (hz : z ∈ K) : 0 < D z :=
    hδB (Metric.closedBall_subset_ball (by linarith) hz.1) z.2 hz.2
  have hRoot : Continuous (fun z : ℝ × ℝ => (2:ℝ)*Real.sqrt (D z)) :=
    continuous_const.mul (Real.continuous_sqrt.comp hD)
  have hDne (z : ℝ × ℝ) (hz : z ∈ K) : (2:ℝ)*Real.sqrt (D z) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hRegK z hz)).ne'
  have hF'cont : ContinuousOn (fun z : ℝ × ℝ => F' z.1 z.2) K :=
    (((hM.comp continuous_snd).continuousOn.div hRoot.continuousOn hDne).mul
      (hJ.comp continuous_snd).continuousOn)
  obtain ⟨A,hA⟩ := hK.bddAbove_image hF'cont.norm
  have hFcont (t : ℝ) : Continuous (F t) :=
    hM.neg.mul (Real.continuous_sqrt.comp (hD.comp (continuous_const.prodMk continuous_id)))
  have hF'0 : ContinuousOn (F' 0) S := by
    apply hF'cont.comp (continuous_const.prodMk continuous_id).continuousOn
    exact fun p hp => ⟨Metric.mem_closedBall_self hhalf.le,hp⟩
  have hF0 : Integrable (F 0) μ := (hFcont 0).continuousOn.integrableOn_compact hS
  have hF'0m : AEStronglyMeasurable (F' 0) μ := (hF'0.integrableOn_compact hS).aestronglyMeasurable
  have hAInt : Integrable (fun _ : ℝ => A) μ := continuous_const.continuousOn.integrableOn_compact hS
  have hAt (t p : ℝ) (ht : 0 < D (t,p)) : HasDerivAt (F · p) (F' t p) t := by
    have hJd : HasDerivAt (fun s : ℝ => s*J p) (J p) t := by simpa using (hasDerivAt_id t).mul_const (J p)
    have hRad : HasDerivAt (fun s => D (s,p)) (-J p) t := by
      simpa only [D,zero_sub] using HasDerivAt.fun_sub (hasDerivAt_const t (R p)) hJd
    have h := HasDerivAt.const_mul (-M p) ((Real.hasDerivAt_sqrt ht.ne').comp t hRad)
    have hCoeff : F' t p = (-M p)*(1/(2*Real.sqrt (D (t,p)))*(-J p)) := by
      unfold F'
      ring
    rw [hCoeff]
    exact h
  have hLoc := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := Metric.ball 0 (δ/2)) (Metric.ball_mem_nhds _ hhalf)
    (Eventually.of_forall (fun t => (hFcont t).aestronglyMeasurable))
    hF0 hF'0m ?_ hAInt ?_).2
  · simpa only [μ,F,D,F',zero_mul,sub_zero] using hLoc
  · filter_upwards [ae_restrict_mem (μ := volume) hS.isClosed.measurableSet] with p hp
    intro t ht
    exact hA ⟨(t,p),⟨Metric.ball_subset_closedBall ht,hp⟩,rfl⟩
  · filter_upwards [ae_restrict_mem (μ := volume) hS.isClosed.measurableSet] with p hp
    intro t ht
    exact hAt t p (hRegK (t,p) ⟨Metric.ball_subset_closedBall ht,hp⟩)

#print axioms compactProperTimeAffine_integral_variation

end SAQG.Foundation
