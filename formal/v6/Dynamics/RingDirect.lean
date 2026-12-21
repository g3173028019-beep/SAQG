import Dynamics.RingPoisson
import Dynamics.RingSqrtMode

/-! Uncut periodic ring energy on the same physical loaded heat
law. The direct square-root mode sum is genuinely absolutely
convergent; the Gaussian dual provides a joint proper-time
majorant, not an assigned renormalized value of that sum. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
namespace SAQG.Full.Dynamics

private theorem integer_gaussian_summable (d : ℝ) (hd : 0 < d) :
    Summable (fun n : ℤ => Real.exp (-d*(n:ℝ)^2)) := by
  have hNat : Summable (fun n : ℕ => Real.exp (-d*(n:ℝ)^2)) := by
    apply Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hd)
    intro n
    cases n with
    | zero => simp
    | succ n =>
      have h : 1 ≤ (n.succ:ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have H := mul_nonneg (sub_nonneg.2 h) (Nat.cast_nonneg (α:=ℝ) n.succ)
      nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa only [Int.cast_natCast] using hNat
  · simpa only [Int.cast_neg,Int.cast_natCast,neg_sq] using hNat

def periodicDirectBody (P : PositiveRingHeat) (l : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  (Real.sqrt t/(4*Real.sqrt Real.pi*l))*P.H t*Real.exp (-t*periodicAxialMomentum l n^2)

private theorem periodicDirectBody_nonneg (P : PositiveRingHeat) (l t : ℝ)
    (hl : 0 < l) (ht : 0 < t) (n : ℤ) : 0 ≤ periodicDirectBody P l n t := by
  unfold periodicDirectBody
  exact mul_nonneg (mul_nonneg (by positivity) (P.bounds t ht).1.le) (Real.exp_pos _).le

private theorem periodicDirectBody_point_summable (P : PositiveRingHeat) (l t : ℝ)
    (hl : 0 < l) (ht : 0 < t) : Summable (fun n : ℤ => periodicDirectBody P l n t) := by
  let d := t*(2*Real.pi/l)^2
  have hd : 0 < d := by unfold d; positivity
  have he (n : ℤ) : periodicDirectBody P l n t =
    (Real.sqrt t/(4*Real.sqrt Real.pi*l))*P.H t*Real.exp (-d*(n:ℝ)^2) := by
    unfold periodicDirectBody periodicAxialMomentum d
    congr 1
    apply congrArg Real.exp
    ring
  simp_rw [he]
  exact (integer_gaussian_summable d hd).mul_left _

private theorem periodicDirectBody_sum (P : PositiveRingHeat) (l t : ℝ)
    (hl : 0 < l) (ht : 0 < t) :
    (∑' n : ℤ, periodicDirectBody P l n t) =
      (8*Real.pi)⁻¹ * ∑' w : ℤ, ringImageBody P w l t := by
  unfold periodicDirectBody ringImageBody
  simp_rw [tsum_mul_left]
  rw [periodic_ring_heat_theta l t hl ht, Real.sqrt_mul Real.pi_pos.le]
  have H :
      Real.sqrt t/(4*Real.sqrt Real.pi*l) *
        (l/(2*(Real.sqrt Real.pi*Real.sqrt t))) = (8*Real.pi)⁻¹ := by
    field_simp
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  rw [← H]
  have he : (∑' w : ℤ, Real.exp (-((w:ℝ)*l)^2/(4*t))) =
      ∑' w : ℤ, Real.exp (-ringRadius w l t) := by
    apply tsum_congr
    intro w
    unfold ringRadius
    apply congrArg Real.exp
    ring
  rw [he]
  ring

private theorem periodicImageBody_point_nonneg (P : PositiveRingHeat) (l t : ℝ)
    (ht : 0 < t) (w : ℤ) : 0 ≤ ringImageBody P w l t :=
  mul_nonneg (P.bounds t ht).1.le (Real.exp_pos _).le

private theorem periodicImageBody_bound_sum (P : PositiveRingHeat) (l t : ℝ)
    (hl : 0 < l) (ht : 0 < t) :
    (∑' w : ℤ, ringImageBody P w l t) ≤
      ringHeatEnvelope P t * ∑' w : ℤ, windingEnvelope P l w := by
  have hB := (windingEnvelope_summable P l hl).mul_left (ringHeatEnvelope P t)
  have hb (w : ℤ) : ringImageBody P w l t ≤ ringHeatEnvelope P t*windingEnvelope P l w := by
    rw [← Real.norm_of_nonneg (periodicImageBody_point_nonneg P l t ht w)]
    exact ringImageBody_bound P w l l t ht hl (half_lt_self hl)
  rw [← tsum_mul_left]
  exact (hB.of_nonneg_of_le (periodicImageBody_point_nonneg P l t ht) hb).tsum_le_tsum hb hB

private theorem periodicImageBody_absolute_integrals (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) :
    Summable (fun w : ℤ => ∫ t, ‖ringImageBody P w l t‖ ∂ringTime) := by
  refine ((windingEnvelope_summable P l hl).mul_left (2*P.amplitude/P.gap)).of_norm_bounded ?_
  intro w
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)), ← ringHeatEnvelope_integral,
    ← integral_mul_const]
  apply integral_mono_ae (ringImageBody_integrable P w l hl).norm
    ((ringHeatEnvelope_int P).mul_const _)
  filter_upwards [ringTime_ae] with t ht
  exact ringImageBody_bound P w l l t ht hl (half_lt_self hl)

/-- A common, integrable majorant comes from the dual winding envelope
after Poisson pointwise. The direct series and both exchanges are
therefore genuine uncut sums, not separate regulator assignments. -/
theorem periodicDirect_integrals_uncut (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) :
    Summable (fun n : ℤ => ∫ t, periodicDirectBody P l n t ∂ringTime) ∧
      (∑' n : ℤ, ∫ t, periodicDirectBody P l n t ∂ringTime) = ringImageEnergy P 0 l := by
  let G := fun t => (8*Real.pi)⁻¹ *(ringHeatEnvelope P t * ∑' w : ℤ, windingEnvelope P l w)
  have hG : Integrable G ringTime := ((ringHeatEnvelope_int P).mul_const _).const_mul _
  have hsum (t : ℝ) (ht : 0 < t) :
      (∑' n : ℤ, periodicDirectBody P l n t) ≤ G t := by
    rw [periodicDirectBody_sum P l t hl ht]
    exact mul_le_mul_of_nonneg_left (periodicImageBody_bound_sum P l t hl ht) (by positivity)
  have hb (n : ℤ) (t : ℝ) (ht : 0 < t) : ‖periodicDirectBody P l n t‖ ≤ G t := by
    rw [Real.norm_of_nonneg (periodicDirectBody_nonneg P l t hl ht n)]
    exact ((periodicDirectBody_point_summable P l t hl ht).le_tsum n
      (fun m _ => periodicDirectBody_nonneg P l t hl ht m)).trans (hsum t ht)
  have hi (n : ℤ) : Integrable (periodicDirectBody P l n) ringTime := by
    apply hG.mono'
    · have hm := P.measurable
      unfold periodicDirectBody
      fun_prop
    · filter_upwards [ringTime_ae] with t ht
      exact hb n t ht
  have hs : Summable (fun n : ℤ => ∫ t, ‖periodicDirectBody P l n t‖ ∂ringTime) := by
    refine summable_of_sum_le (c:=∫ t, G t ∂ringTime) (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_
    intro s
    rw [← integral_finsetSum s (fun n _ => (hi n).norm)]
    apply integral_mono_ae (integrable_finsetSum s (fun n _ => (hi n).norm)) hG
    filter_upwards [ringTime_ae] with t ht
    simp_rw [Real.norm_of_nonneg (periodicDirectBody_nonneg P l t hl ht _)]
    exact ((periodicDirectBody_point_summable P l t hl ht).sum_le_tsum s
      (fun n _ => periodicDirectBody_nonneg P l t hl ht n)).trans (hsum t ht)
  constructor
  · exact hs.of_norm_bounded (fun n => norm_integral_le_integral_norm _)
  · rw [integral_tsum_of_summable_integral_norm hi hs]
    calc
      _ = ∫ t, (8*Real.pi)⁻¹ * (∑' w : ℤ, ringImageBody P w l t) ∂ringTime := by
        apply integral_congr_ae
        exact ringTime_ae.mono (fun t ht => periodicDirectBody_sum P l t hl ht)
      _ = _ := by
        rw [integral_const_mul,← integral_tsum_of_summable_integral_norm
          (fun w => ringImageBody_integrable P w l hl)
          (periodicImageBody_absolute_integrals P l hl)]
        simp only [ringImageEnergy,mul_zero,Real.cos_zero,one_mul,ringImage]

/-- Original uncut periodic rest energy as an absolute sum of the
signed square-root traces. -/
theorem periodic_loaded_square_root_hasSum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (x a b δ l : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hl : 0 < l) :
    HasSum (fun n : ℤ => l⁻¹*axialSqrtMode S x a b (periodicAxialMomentum l n))
      (ringImageEnergy (loadedAxialHeat S x a b δ ha hb hd hg) 0 l) := by
  let P := loadedAxialHeat S x a b δ ha hb hd hg
  have he (n : ℤ) : l⁻¹*axialSqrtMode S x a b (periodicAxialMomentum l n) =
      ∫ t, periodicDirectBody P l n t ∂ringTime := by
    rw [axialSqrtMode_heat S x a b _ δ hx ha.le hb.le hg,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    unfold periodicDirectBody axialModeBody P loadedAxialHeat
    ring
  simp_rw [he]
  obtain ⟨hs,h⟩ := periodicDirect_integrals_uncut P l hl
  exact h ▸ hs.hasSum

#print axioms periodicDirect_integrals_uncut
#print axioms periodic_loaded_square_root_hasSum
end SAQG.Full.Dynamics
