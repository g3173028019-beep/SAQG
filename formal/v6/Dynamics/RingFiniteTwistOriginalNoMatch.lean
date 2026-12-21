import Dynamics.RingFiniteTwistOriginalSum
import Dynamics.RingFiniteTwistMeasured

/-! The literal §23 finite preparation of twists: combine the
oriented original image series before applying the measured obstruction.
The possible common slope is forced to the bulk value by the true
high-harmonic limit, not assumed as part of the matching criterion. -/
noncomputable section
open MeasureTheory Set Filter Topology SAQG.Quantum
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {β : Type*} [Fintype β]

def ringOriginalFiniteTwistReading (S : SpectralPort ι) (M x a b l : ℝ)
    (weights angles : β → ℝ) (h : ℕ) : ℝ :=
  ∑ j, weights j * ringLoadedImageQuotient S M x a b (angles j) l (h:ℤ) 0

private theorem fold_finite_weighted_winding (weights angles : β → ℝ) (R : ℕ → ℝ)
    (B C : ℝ) (hweight : ∑ j, weights j = 1)
    (hR : ∀ j, Summable (fun w : ℕ => Real.cos ((w:ℝ)*angles j)*R w)) :
    (∑ j, weights j*(B+C*(∑' w : ℕ, Real.cos ((w:ℝ)*angles j)*R w))) =
      B+C*(∑' w, twistFourierCoefficient weights angles w*R w) := by
  let G := fun (j : β) (w : ℕ) => Real.cos ((w:ℝ)*angles j)*R w
  have hG (j : β) : Summable (G j) := hR j
  have hf (w : ℕ) : (∑ j, weights j*G j w) =
      twistFourierCoefficient weights angles w*R w := by
    unfold twistFourierCoefficient
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  change (∑ j, weights j*(B+C*(∑' w,G j w))) = _
  calc
    _ = (∑ j, (weights j*B + weights j*(C*(∑' w,G j w)))) := by simp_rw [mul_add]
    _ = (∑ j, weights j)*B + C*(∑ j, ∑' w,weights j*G j w) := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tsum_mul_left]
      ring
    _ = B+C*(∑' w, ∑ j, weights j*G j w) := by
      rw [hweight,one_mul,Summable.tsum_finsetSum (fun j _ => (hG j).mul_left (weights j))]
    _ = _ := by simp_rw [hf]

theorem ring_original_finite_twist_oriented_winding (S : SpectralPort ι)
    (M x a b l δ : ℝ) (weights angles : β → ℝ) (h : ℕ)
    (hh : 0 < h) (hδ : 0 < δ) (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    (hg : ∀ i, δ ≤ S.mass i^2) (hweight : ∑ j,weights j = 1) :
    let ν := ringPhysicalPairMeasure S x a b
    let r := (((h:ℕ):ℝ)^2)⁻¹
    ringOriginalFiniteTwistReading S M x a b l weights angles h =
      (M/(4*Real.pi))*infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg) +
        2*(M/(32*Real.pi^2))*(∑' w : ℕ,
          twistFourierCoefficient weights angles w*ringResolvedPositiveImage ν l r w) := by
  intro ν r
  let R := ringResolvedPositiveImage ν l r
  let B := (M/(4*Real.pi))*infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg)
  let C := 2*(M/(32*Real.pi^2))
  let G := fun (j : β) (w : ℕ) => Real.cos ((w:ℝ)*angles j)*R w
  have hG (j : β) : Summable (G j) := by
    have HZ := ring_original_winding_norm_summable S x a b (angles j) l δ (h:ℤ) hδ hl hg
    have H : Summable (fun w : ℕ => ‖ringOriginalWindingAtNull S x a b (angles j) l (h:ℤ) (w:ℤ)‖) :=
      HZ.comp_injective (show Function.Injective (fun w : ℕ => (w:ℤ)) from Int.ofNat_injective)
    refine (H.of_nonneg_of_le (fun _ => norm_nonneg _) fun w => ?_).of_norm
    change ‖G j w‖ ≤ ‖ringOriginalWindingAtNull S x a b (angles j) l (h:ℤ) (w:ℤ)‖
    by_cases hw : w=0
    · simpa [G,R,ringResolvedPositiveImage,hw] using
        (norm_nonneg (ringOriginalWindingAtNull S x a b (angles j) l (h:ℤ) (0:ℤ)))
    · apply le_of_eq
      congr 1
      symm
      unfold ringOriginalWindingAtNull G R ringResolvedPositiveImage
      rw [ite_eq_right hw]
      exact ring_original_positive_winding_is_resolved S x a b (angles j) l δ h w hh
        (Nat.pos_of_ne_zero hw) hδ hl hg
  have hangle (j : β) :
      ringLoadedImageQuotient S M x a b (angles j) l (h:ℤ) 0 =
        B+C*(∑' w,G j w) :=
    ring_original_quotient_as_positive_winding S M x a b (angles j) l δ h hh hδ hl ha hb hg
  unfold ringOriginalFiniteTwistReading
  simp_rw [hangle]
  exact fold_finite_weighted_winding weights angles R B C hweight hG

theorem ring_original_finite_twist_reading_high_harmonic (S : SpectralPort ι)
    (M x a b l δ : ℝ) (weights angles : β → ℝ) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2)
    (hweight : ∑ j, weights j = 1) :
    Tendsto (ringOriginalFiniteTwistReading S M x a b l weights angles) atTop
      (𝓝 ((M/(4*Real.pi))*infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg))) := by
  let B := (M/(4*Real.pi))*infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg)
  have H : Tendsto (ringOriginalFiniteTwistReading S M x a b l weights angles) atTop
      (𝓝 (∑ j, weights j*B)) := by
    unfold ringOriginalFiniteTwistReading
    exact tendsto_finsetSum Finset.univ fun j _ =>
      (ring_original_null_slope_high_harmonic S M x a b (angles j) l δ ha hb hδ hl hg).const_mul (weights j)
  rw [← Finset.sum_mul,hweight,one_mul] at H
  exact H

private theorem exposure_area_ne_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    exposureMeasure a b univ ≠ 0 := by
  unfold exposureMeasure
  rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,
    Measure.restrict_apply_univ,Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 ha).ne' (ENNReal.ofReal_pos.2 hb).ne'

theorem ring_original_finite_twist_no_common_reading (S : SpectralPort ι)
    (M x a b l δ : ℝ) (weights angles : β → ℝ)
    (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hl : 0 < l)
    (hg : ∀ i, δ ≤ S.mass i^2) (hweights : ∀ j, 0 ≤ weights j)
    (hweight : ∑ j,weights j = 1)
    (hvis : ∀ᵐ q ∂exposureMeasure a b,
      let B := max 0 (x+a+b)
      let c := clippedLoad x B (le_max_left _ _) q
      let P := loadedPort S c.val c.property.1
      ∃ i j, 0 < P.p i ∧ 0 < P.p j ∧ P.mass i ≠ P.mass j)
    (h : ℕ → ℕ) (hpos : ∀ n, 0 < h n) (hlim : Tendsto h atTop atTop)
    (common : ℝ) :
    ¬ ∀ n, ringOriginalFiniteTwistReading S M x a b l weights angles (h n) = common := by
  intro hall
  let B := (M/(4*Real.pi))*infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg)
  let C := 2*(M/(32*Real.pi^2))
  let R := fun n => ∑' w : ℕ,twistFourierCoefficient weights angles w*
      ringResolvedPositiveImage (ringPhysicalPairMeasure S x a b) l (((h n:ℕ):ℝ)^2)⁻¹ w
  have hB : common=B := tendsto_nhds_unique_of_forall
    (tendsto_const_nhds (x:=common))
    ((ring_original_finite_twist_reading_high_harmonic S M x a b l δ weights angles ha hb
      hδ hl hg hweight).comp hlim) (fun n => (hall n).symm)
  apply ring_original_measured_no_finite_twist_cancellation S x a b l δ hδ hl hg weights angles
    hweights hweight (exposure_area_ne_zero a b ha hb) hvis h hpos hlim
  intro n
  change R n=0
  have hf : ringOriginalFiniteTwistReading S M x a b l weights angles (h n) = B+C*R n :=
    ring_original_finite_twist_oriented_winding S M x a b l δ weights angles (h n)
      (hpos n) hδ hl ha hb hg hweight
  rw [hall n,hB] at hf
  have z : C*R n=0 := by linarith only [hf]
  exact (mul_eq_zero.1 z).resolve_left (show 0 < C by unfold C; positivity).ne'

theorem ring_original_finite_twist_no_common_reading_unbounded (S : SpectralPort ι)
    (M x a b l δ : ℝ) (weights angles : β → ℝ)
    (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hl : 0 < l)
    (hg : ∀ i, δ ≤ S.mass i^2) (hweights : ∀ j, 0 ≤ weights j)
    (hweight : ∑ j,weights j = 1)
    (hvis : ∀ᵐ q ∂exposureMeasure a b,
      let B := max 0 (x+a+b)
      let c := clippedLoad x B (le_max_left _ _) q
      let P := loadedPort S c.val c.property.1
      ∃ i j, 0 < P.p i ∧ 0 < P.p j ∧ P.mass i ≠ P.mass j)
    (h : ℕ → ℕ) (hpos : ∀ n, 0 < h n) (hu : ∀ N, ∃ n, N ≤ h n)
    (common : ℝ) :
    ¬ ∀ n, ringOriginalFiniteTwistReading S M x a b l weights angles (h n) = common := by
  intro hall
  let g := fun N => h (Classical.choose (hu N))
  have hgLim : Tendsto g atTop atTop := tendsto_atTop_mono
    (fun N => Classical.choose_spec (hu N)) tendsto_id
  exact ring_original_finite_twist_no_common_reading S M x a b l δ weights angles hM ha hb
    hδ hl hg hweights hweight hvis g (fun N => hpos (Classical.choose (hu N))) hgLim common
    (fun N => hall (Classical.choose (hu N)))

#print axioms ring_original_finite_twist_oriented_winding
#print axioms ring_original_finite_twist_reading_high_harmonic
#print axioms ring_original_finite_twist_no_common_reading
#print axioms ring_original_finite_twist_no_common_reading_unbounded
end SAQG.Full.Dynamics
