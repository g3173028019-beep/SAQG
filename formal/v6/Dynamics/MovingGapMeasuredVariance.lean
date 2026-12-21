import Dynamics.MovingGapNarrowPacket
import Dynamics.MovingGapPacketMean

/-! The actual source narrow-packet variance coefficient with finite cubic
remainder, for any bounded centered load packet. -/
namespace SAQG.Full.Dynamics
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1100000

theorem actual_pair_narrow_packet_variance {A : Type*} [MeasurableSpace A]
    (P : Support ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (t : A → ℝ)
    (M x a b d : ℝ) (hM : 0<M) (hx : 0<x) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ j ∈ P.levels, d≤j.mass^2)
    (ht : ∀ᵐ q ∂μ, |t q|≤x/2) (hi : Integrable t μ)
    (hmean : ∫ q, t q ∂μ = 0)
    (hwork : Integrable (fun q => M*guideWorkJ P (x+t q) a b/(4*Real.pi)) μ) :
    let F := fun y => M*guideWorkJ P y a b/(4*Real.pi)
    |(∫ q, F (x+t q) ∂μ)-F x-
      (deriv (deriv F) x/2)*(∫ q, (t q)^2 ∂μ)| ≤
      (pairCM M*(a*b)*(2/x^4))*(∫ q, |t q|^3 ∂μ) := by
  intro F
  let B := pairCM M*(a*b)*(2/x^4)
  let ν := (guideCDF P d hd hg).measure
  have hν : ν univ=1 := guide_measure_unit P d hd hg
  letI : IsFiniteMeasure ν := ⟨by rw [hν]; norm_num⟩
  letI : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  have harea : ((exposureMeasure a b).prod ν).real univ = a*b := by
    rw [Measure.real_def,← univ_prod_univ,Measure.prod_prod,hν,mul_one]
    unfold exposureMeasure
    rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
      ENNReal.toReal_mul,← Measure.real_def,← Measure.real_def,
      Real.volume_real_Ioc_of_le ha.le, Real.volume_real_Ioc_of_le hb.le,sub_zero,sub_zero]
  have h2 : Integrable (fun q => (t q)^2) μ := by
    refine (integrable_const ((x/2)^2:ℝ)).mono' (hi.aestronglyMeasurable.pow _) ?_
    filter_upwards [ht] with q hq
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hq _
  have h3 : Integrable (fun q => |t q|^3) μ := by
    have hv : AEStronglyMeasurable (fun q => |t q|^3) μ := by
      have hv0 := hi.aestronglyMeasurable.norm.pow 3
      have e : ((fun q : A => ‖t q‖)^3) = fun q => |t q|^3 := by
        funext q
        change ‖t q‖^3 = |t q|^3
        rw [Real.norm_eq_abs]
      exact e ▸ hv0
    refine (integrable_const ((x/2)^3:ℝ)).mono' hv ?_
    filter_upwards [ht] with q hq
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _) hq _
  have hP : ∀ᵐ q ∂μ,
      |F (x+t q)-F x-deriv F x*t q-(deriv (deriv F) x/2)*(t q)^2|≤B*|t q|^3 := by
    filter_upwards [ht] with q hq
    have H := actual_pair_narrow_pointwise_remainder P M x (t q) a b d hM hx ha hb hd hg hq
    change |F (x+t q)-F x-t q*deriv F x-((t q)^2/2)*deriv (deriv F) x| ≤
      pairCM M*((exposureMeasure a b).prod ν).real univ*(2*|t q|^3/x^4) at H
    rw [harea] at H
    rw [show F (x+t q)-F x-deriv F x*t q-(deriv (deriv F) x/2)*(t q)^2 =
      F (x+t q)-F x-t q*deriv F x-((t q)^2/2)*deriv (deriv F) x by ring]
    unfold B
    convert H using 1 <;> ring
  exact narrow_packet_mean_from_uniform_remainder μ t h3 hi h2 hmean
    (fun q => F (x+t q)) hwork (F x) (deriv F x) (deriv (deriv F) x) B hP

#print axioms actual_pair_narrow_packet_variance
end
end SAQG.Full.Dynamics
