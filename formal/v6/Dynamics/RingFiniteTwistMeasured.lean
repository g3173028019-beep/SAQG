import Dynamics.RingPhysicalTwistObstruction
import Dynamics.RingFiniteTwistObstruction
import Dynamics.RingVisiblePair

/-! Actual finite preparation weights and angles taken from the original
ring, with the actual finite loaded port and measure. -/
noncomputable section
open MeasureTheory Set Filter Topology SAQG.Quantum
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {β : Type*} [Fintype β]

theorem ring_finite_twist_coefficient_bounded (b θ : β → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hsum : ∑ i,b i = 1) (w : ℕ) : |twistFourierCoefficient b θ w| ≤ 1 := by
  unfold twistFourierCoefficient
  calc
    _ ≤ ∑ i, |b i*Real.cos ((w:ℝ)*θ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,b i := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hb i)]
      exact mul_le_of_le_one_right (hb i) (Real.abs_cos_le_one _)
    _ = 1 := hsum

theorem ring_original_measured_no_finite_twist_cancellation (S : SpectralPort ι)
    (x a b l δ : ℝ) (hδ : 0 < δ) (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2)
    (weights angles : β → ℝ) (hb : ∀ i, 0 ≤ weights i) (hweight : ∑ i,weights i = 1)
    (hEx : exposureMeasure a b Set.univ ≠ 0)
    (hvis : ∀ᵐ q ∂exposureMeasure a b,
      let B := max 0 (x+a+b)
      let c := clippedLoad x B (le_max_left _ _) q
      let P := loadedPort S c.val c.property.1
      ∃ i j, 0 < P.p i ∧ 0 < P.p j ∧ P.mass i ≠ P.mass j)
    (h : ℕ → ℕ) (hpos : ∀ n, 0 < h n) (hlim : Tendsto h atTop atTop) :
    ¬ ∀ n, (∑' w,twistFourierCoefficient weights angles w*
      ringResolvedPositiveImage (ringPhysicalPairMeasure S x a b) l (((h n:ℕ):ℝ)^2)⁻¹ w) = 0 := by
  obtain ⟨w₀,hw₀,hc₀,hlo⟩ := finite_twist_first_visible weights angles hb hweight
  exact ring_resolved_twists_no_unbounded_match (ringPhysicalPairMeasure S x a b) l δ _
    hδ hl (twistFourierCoefficient weights angles)
    (ring_finite_twist_coefficient_bounded weights angles hb hweight) w₀ hw₀ hc₀ hlo
    (ring_physical_pair_support_box S x a b δ hg) (ring_original_visible_pair_nonzero S x a b hEx hvis)
    h hpos hlim

#print axioms ring_finite_twist_coefficient_bounded
#print axioms ring_original_measured_no_finite_twist_cancellation
end SAQG.Full.Dynamics
