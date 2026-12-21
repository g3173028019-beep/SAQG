import Dynamics.RingLoadedPropagatingImages
import Dynamics.RingNullContinuity

/-! The continued image quotient is an extension of the actual Euclidean
finite-ring response, and its exact derivative is the null-pole read. -/
noncomputable section
open MeasureTheory Set SAQG.Quantum SAQG.Causal
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ring_original_kernel_equals_image_extension (S : SpectralPort ι)
    (M x a b θ l p δ : ℝ) (h : ℤ) (hx : 0 ≤ x)
    (hδ : 0 < δ) (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2) :
    let z := p^2+probeMomentum l h^2
    loadedRingProbeKernel S M x a b θ l p h =
      z*ringLoadedImageQuotient S M x a b θ l h z := by
  intro z
  have H := ring_original_loaded_propagating_images S M x a b θ l p δ h hx hδ hl hg
  change loadedRingProbeKernel S M x a b θ l p h = _ at H
  rw [H]
  unfold ringLoadedImageQuotient z
  ring

theorem ring_original_image_extension_null_value_and_slope (S : SpectralPort ι)
    (M x a b θ l δ : ℝ) (h : ℤ) (hδ : 0 < δ) (hl : 0 < l)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    let K := fun z => z*ringLoadedImageQuotient S M x a b θ l h z
    K 0 = 0 ∧ HasDerivAt K ((M/(32*Real.pi^2)) *
      ∑' w : ℤ, ∫ q, ∫ t,
        ringPairImageTime (massSquaredMix q) θ l q.2 h w t ∂ringTime
        ∂ringPhysicalPairMeasure S x a b) 0 := by
  intro K
  constructor
  · simp [K]
  · have H := ring_loaded_null_extension_derivative S M x a b θ l δ h hδ hl hg
    simpa only [K,ringLoadedImageQuotient,mul_zero,add_zero] using H

#print axioms ring_original_kernel_equals_image_extension
#print axioms ring_original_image_extension_null_value_and_slope
end SAQG.Full.Dynamics
