import Dynamics.RingFullImageExchange

/-! The image rule on the actual ordered product law of the finite
body and the original measured exposure, retaining the Feynman fraction. -/
noncomputable section
open MeasureTheory Set ProbabilityTheory SAQG.Quantum SAQG.Causal
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ringPhysicalPairKernel (S : SpectralPort ι) (x a b : ℝ) :
    Kernel (ℝ×ℝ) ResolvedPair :=
  (pairSamplingKernel S (max 0 (x+a+b))).comap
    (clippedLoad x (max 0 (x+a+b)) (le_max_left _ _))
    (clippedLoad_measurable x (max 0 (x+a+b)) (le_max_left _ _))

instance ringPhysicalPairKernel_markov (S : SpectralPort ι) (x a b : ℝ) :
    IsMarkovKernel (ringPhysicalPairKernel S x a b) := by unfold ringPhysicalPairKernel; infer_instance

def ringPhysicalPairMeasure (S : SpectralPort ι) (x a b : ℝ) : Measure ResolvedPair :=
  ringPhysicalPairKernel S x a b ∘ₘ exposureMeasure a b

instance ringPhysicalPairMeasure_finite (S : SpectralPort ι) (x a b : ℝ) :
    IsFiniteMeasure (ringPhysicalPairMeasure S x a b) := by
  have : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  unfold ringPhysicalPairMeasure
  infer_instance

theorem ring_physical_pair_mass_gap (S : SpectralPort ι) (x a b δ : ℝ)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    ∀ᵐ q ∂ringPhysicalPairMeasure S x a b, δ ≤ massSquaredMix q := by
  change ∀ᵐ q ∂(ringPhysicalPairKernel S x a b ∘ₘ exposureMeasure a b),
    massSquaredMix q ∈ Ici δ
  rw [Measure.ae_comp_iff (massSquaredMix_measurable measurableSet_Ici)]
  filter_upwards with q
  unfold ringPhysicalPairKernel
  rw [Kernel.comap_apply]
  have H := axialGapKernel_gap S (max 0 (x+a+b)) δ
    (clippedLoad x (max 0 (x+a+b)) (le_max_left _ _) q) hg
  unfold axialGapKernel at H
  rw [Kernel.map_apply _ massSquaredMix_measurable,
    ae_map_iff massSquaredMix_measurable.aemeasurable (measurableSet_Ici : MeasurableSet (Ici δ))] at H
  exact H

theorem ring_physical_pair_fraction (S : SpectralPort ι) (x a b : ℝ) :
    ∀ᵐ q ∂ringPhysicalPairMeasure S x a b, q.2 ∈ Ioo (0:ℝ) 1 := by
  unfold ringPhysicalPairMeasure
  rw [Measure.ae_comp_iff (measurable_snd measurableSet_Ioo)]
  filter_upwards with q
  unfold ringPhysicalPairKernel
  rw [Kernel.comap_apply]
  have := parameter_probability
  unfold pairSamplingKernel
  rw [Kernel.prod_apply,Kernel.const_apply]
  refine (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioo)).2 ?_
  exact Filter.Eventually.of_forall (fun _ => parameter_ae)

theorem ring_physical_pair_heat_images (S : SpectralPort ι) (x a b θ l z δ : ℝ)
    (h : ℤ) (hδ : 0 < δ) (hl : 0 < l) (hz : 0 ≤ z)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    let μ := ringPhysicalPairMeasure S x a b
    let m := fun q => massSquaredMix q + parameterFraction q.2*z
    (∑' n : ℤ, ∫ q, (2/l)*(Real.pi/2) *
      (((m q)+(ringMomentum θ l n+q.2*probeMomentum l h)^2)^(3/2:ℝ))⁻¹ ∂μ) =
    ∑' w : ℤ, ∫ q, ∫ t, ringPairImageTime (m q) θ l q.2 h w t ∂ringTime ∂μ := by
  intro μ m
  have hm : Measurable m := by
    unfold m parameterFraction
    exact massSquaredMix_measurable.add (by fun_prop)
  apply ring_propagating_measured_image_exchange μ m Prod.snd θ l δ h hδ hl hm measurable_snd
  filter_upwards [ring_physical_pair_mass_gap S x a b δ hg,ring_physical_pair_fraction S x a b]
    with q hq hu
  exact hq.trans (le_add_of_nonneg_right (by
    unfold parameterFraction
    exact mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)) hz))

#print axioms ring_physical_pair_mass_gap
#print axioms ring_physical_pair_fraction
#print axioms ring_physical_pair_heat_images
end SAQG.Full.Dynamics
