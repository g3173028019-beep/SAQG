import Dynamics.RingPropagatingAtomicFubini
import Dynamics.RingPropagatingProperTime

/-! The uncut image sum admits a uniform integrable bound in the
Feynman fraction and hence an exact finite-measure exchange. The
original resolved atomic pair has exactly the same direct integral. -/
noncomputable section
open MeasureTheory Set SAQG.Causal
namespace SAQG.Full.Dynamics

theorem ringPairDirect_time_exact (m θ l u : ℝ) (h n : ℤ)
    (hm : 0 < m) :
    (∫ t, ringPairDirectTime m θ l u h n t ∂ringTime) =
      (2/l)*(Real.pi/2) *
        ((m+(ringMomentum θ l n+u*probeMomentum l h)^2)^(3/2:ℝ))⁻¹ := by
  let d := m+(ringMomentum θ l n+u*probeMomentum l h)^2
  have hd : 0 < d := add_pos_of_pos_of_nonneg hm (sq_nonneg _)
  have E : ringPairDirectTime m θ l u h n =
      fun t => ((2/l)*Real.sqrt Real.pi)*(t^(1/2:ℝ)*Real.exp (-d*t)) := by
    funext t
    unfold ringPairDirectTime
    rw [Real.sqrt_eq_rpow t]
    unfold d
    have h : -t*(m+(ringMomentum θ l n+u*probeMomentum l h)^2) =
      -(m+(ringMomentum θ l n+u*probeMomentum l h)^2)*t := by ring
    rw [h]
    ring
  rw [E,integral_const_mul,mul_assoc,← ring_resolved_pair_proper_time d hd]
  ring

theorem ring_positive_exchange {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : ℤ → X → ℝ) (G : X → ℝ)
    (hG : Integrable G μ) (hm : ∀ n, AEStronglyMeasurable (A n) μ)
    (ha : ∀ᵐ x ∂μ, ∀ n, 0 ≤ A n x)
    (hs : ∀ᵐ x ∂μ, Summable (fun n => A n x) ∧ (∑' n, A n x) ≤ G x) :
    (∑' n, ∫ x, A n x ∂μ) = ∫ x, (∑' n, A n x) ∂μ := by
  have hI (n : ℤ) : Integrable (A n) μ := by
    apply hG.mono' (hm n)
    filter_upwards [ha,hs] with x hx hh
    rw [Real.norm_of_nonneg (hx n)]
    exact (hh.1.le_tsum n (fun k _ => hx k)).trans hh.2
  have hSum : Summable (fun n => ∫ x, ‖A n x‖ ∂μ) := by
    refine summable_of_sum_le (c:=∫ x, G x ∂μ) (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_
    intro s
    rw [← integral_finsetSum s (fun n _ => (hI n).norm)]
    apply integral_mono_ae (integrable_finsetSum s (fun n _ => (hI n).norm)) hG
    filter_upwards [ha,hs] with x hx hh
    simp_rw [Real.norm_of_nonneg (hx _)]
    exact (hh.1.sum_le_tsum s (fun n _ => hx n)).trans hh.2
  exact integral_tsum_of_summable_integral_norm hI hSum

#print axioms ringPairDirect_time_exact
#print axioms ring_positive_exchange
end SAQG.Full.Dynamics
