import Dynamics.RingTwistMeasuredImageJoin
import Dynamics.RingPhysicalTwistObstruction
import Dynamics.RingFiniteTwistObstruction
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Absolute summability and sign pairing identify the zero and positive
indices of the original integer winding series. -/
noncomputable section
open MeasureTheory Set Filter Topology SAQG.Quantum ProbabilityTheory
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {β : Type*} [Fintype β]

def ringOriginalWindingAtNull (S : SpectralPort ι) (x a b θ l : ℝ) (h w : ℤ) : ℝ :=
  ∫ q, ∫ t, ringPairImageTime (massSquaredMix q) θ l q.2 h w t
    ∂ringTime ∂ringPhysicalPairMeasure S x a b

theorem ring_even_null_image_winding_neg (A B θ l t : ℝ) (h w : ℤ) :
    ringEvenImageNull A B θ l h (-w) t = ringEvenImageNull A B θ l h w t := by
  unfold ringEvenImageNull ringRadius
  simp only [Int.cast_neg,neg_mul,Real.cos_neg,neg_sq]

theorem ring_original_winding_even (S : SpectralPort ι)
    (x a b θ l δ : ℝ) (h : ℤ) (hδ : 0 < δ) (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2) :
    Function.Even (ringOriginalWindingAtNull S x a b θ l h) := by
  intro w
  unfold ringOriginalWindingAtNull
  rw [ring_original_null_winding_as_even_image S x a b θ l δ h (-w) hδ hl hg,
      ring_original_null_winding_as_even_image S x a b θ l δ h w hδ hl hg]
  simp_rw [ring_even_null_image_winding_neg]

set_option maxHeartbeats 1500000 in
theorem ring_original_winding_norm_summable (S : SpectralPort ι)
    (x a b θ l δ : ℝ) (h : ℤ) (hδ : 0 < δ) (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2) :
    Summable (fun w : ℤ => ‖ringOriginalWindingAtNull S x a b θ l h w‖) := by
  let ν := ringPairBaseMeasure S x a b
  let P := pointRingHeat δ δ hδ le_rfl
  let E := ringHeatEnvelope P
  let W := windingEnvelope P l
  have hE : Integrable E ringTime := ringHeatEnvelope_int P
  have hs : Summable (fun w => (ν.real univ * (∫ t,E t ∂ringTime))*W w) :=
    (windingEnvelope_summable P l hl).mul_left _
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => ?_)
  let G := fun (q : ℝ×ℝ) (t : ℝ) => ringEvenImageNull q.1 q.2 θ l h w t
  let Q := (∫ t,E t ∂ringTime)*W w
  have hQa : ∀ᵐ q ∂ν, ‖∫ t,G q t ∂ringTime‖ ≤ Q := by
    filter_upwards [ring_pair_base_gap S x a b δ hg] with q hq
    have he : ∀ᵐ t ∂ringTime, ‖G q t‖ ≤ E t*W w := by
      filter_upwards [ringTime_ae] with t ht
      exact ring_even_image_null_bound _ _ _ _ _ _ _ _ hδ hq.1 hq.2 hl ht
    refine (norm_integral_le_integral_norm _).trans ?_
    dsimp only [Q]
    rw [← integral_mul_const]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hE.mul_const _) he
  unfold ringOriginalWindingAtNull
  rw [ring_original_null_winding_as_even_image S x a b θ l δ h w hδ hl hg]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hD := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun q : ℝ×ℝ => norm_nonneg (∫ t,G q t ∂ringTime)))
    (integrable_const Q) hQa
  simpa [Q,mul_assoc] using hD


theorem ring_original_quotient_as_positive_winding (S : SpectralPort ι)
    (M x a b θ l δ : ℝ) (h : ℕ) (hh : 0 < h) (hδ : 0 < δ) (hl : 0 < l)
    (ha : 0 < a) (hb : 0 < b) (hg : ∀ i, δ ≤ S.mass i^2) :
    let ν := ringPhysicalPairMeasure S x a b
    let r := (((h:ℕ):ℝ)^2)⁻¹
    ringLoadedImageQuotient S M x a b θ l (h:ℤ) 0 =
      (M/(4*Real.pi))*infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg) +
        2*(M/(32*Real.pi^2))*(∑' w : ℕ, Real.cos ((w:ℝ)*θ)*ringResolvedPositiveImage ν l r w) := by
  let ν := ringPhysicalPairMeasure S x a b
  let r := (((h:ℕ):ℝ)^2)⁻¹
  let F := ringOriginalWindingAtNull S x a b θ l (h:ℤ)
  let c := M/(32*Real.pi^2)
  let G := fun w : ℕ => Real.cos ((w:ℝ)*θ)*ringResolvedPositiveImage ν l r w
  have hfAbs := ring_original_winding_norm_summable S x a b θ l δ (h:ℤ) hδ hl hg
  have hf := hfAbs.of_norm
  have he := ring_original_winding_even S x a b θ l δ (h:ℤ) hδ hl hg
  have hsum := tsum_int_eq_zero_add_two_mul_tsum_pnat (f:=F) he hf
  have hFG (w : ℕ) (hw : 0 < w) : F (w:ℤ) = G w := by
    unfold F ringOriginalWindingAtNull G ringResolvedPositiveImage
    rw [if_neg hw.ne']
    exact ring_original_positive_winding_is_resolved S x a b θ l δ h w hh hw hδ hl hg
  have hG : Summable G := by
    refine ((hfAbs.comp_injective (show Function.Injective (fun w : ℕ => (w:ℤ)) from Int.ofNat_injective)).of_nonneg_of_le
      (fun w => norm_nonneg (G w)) (fun w => ?_)).of_norm
    by_cases he : w=0
    · subst w
      simp [G,ringResolvedPositiveImage]
    · exact (congrArg norm (hFG w (Nat.pos_of_ne_zero he))).ge
  have hp : (∑' w : ℕ+, F (w:ℤ)) = ∑' w : ℕ, G w := by
    rw [← tsum_zero_pnat_eq_tsum_nat hG]
    have hzG : G 0 = 0 := by simp [G,ringResolvedPositiveImage]
    rw [hzG,zero_add]
    exact tsum_congr fun w : ℕ+ => hFG (w:ℕ) w.property
  have hz : F 0 = (8*Real.pi)*infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg) :=
    original_null_zero_image_line_density S x a b δ l θ (h:ℤ) ha hb hδ hg
  change ringLoadedImageQuotient S M x a b θ l (h:ℤ) 0 = _
  unfold ringLoadedImageQuotient
  simp only [mul_zero,add_zero]
  change c*(∑' w : ℤ,F w) =
    (M/(4*Real.pi))*infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg) +
    2*c*(∑' w : ℕ,G w)
  rw [hsum,hp,hz,two_nsmul,mul_add]
  have hc : c*(8*Real.pi) = M/(4*Real.pi) := by
    unfold c
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [← mul_assoc,hc]
  ring

#print axioms ring_even_null_image_winding_neg
#print axioms ring_original_winding_even
#print axioms ring_original_winding_norm_summable
#print axioms ring_original_quotient_as_positive_winding
end SAQG.Full.Dynamics
