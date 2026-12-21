import Dynamics.MixedPairMeasure

/-! Bochner version of the exact original conditional ordered-pair
weights, obtained by equality of the underlying physical measures. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ringPairParameterMap (S : SpectralPort ι) (B : ℝ) (c : LoadRange B)
    (i j : ι) (u : ℝ) : ResolvedPair :=
  (((loadedPort S c.val c.property.1).mass i, (loadedPort S c.val c.property.1).mass j),u)

theorem ringPairParameterMap_measurable (S : SpectralPort ι) (B : ℝ)
    (c : LoadRange B) (i j : ι) : Measurable (ringPairParameterMap S B c i j) := by
  unfold ringPairParameterMap
  fun_prop

theorem ring_pair_sampling_exact_measure (S : SpectralPort ι) (B : ℝ)
    (c : LoadRange B) :
    pairSamplingKernel S B c = ∑ ij : ι×ι,
      ENNReal.ofReal (loadedPairWeight S c.val c.property.1 ij.1 ij.2) •
        parameterMeasure.map (ringPairParameterMap S B c ij.1 ij.2) := by
  ext A hA
  let f : ResolvedPair → ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  calc
    _ = ∫⁻ q, f q ∂pairSamplingKernel S B c := (lintegral_indicator_one hA).symm
    _ = _ := by
      rw [lintegral_samplingKernel S B c f hf, ← lintegral_indicator_one hA]
      change _ = ∫⁻ q, f q ∂(∑ ij : ι×ι,
        ENNReal.ofReal (loadedPairWeight S c.val c.property.1 ij.1 ij.2) •
          parameterMeasure.map (ringPairParameterMap S B c ij.1 ij.2))
      rw [lintegral_finsetSum_measure]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [lintegral_smul_measure,smul_eq_mul,
        lintegral_map hf (ringPairParameterMap_measurable S B c ij.1 ij.2)]
      rfl

theorem ring_pair_sampling_exact_integral (S : SpectralPort ι) (B : ℝ)
    (c : LoadRange B) (G : ResolvedPair → ℝ) (C : ℝ)
    (hG : Measurable G) (hb : ∀ q, ‖G q‖ ≤ C) :
    (∫ q, G q ∂pairSamplingKernel S B c) = ∑ ij : ι×ι,
      loadedPairWeight S c.val c.property.1 ij.1 ij.2 *
        (∫ u, G (ringPairParameterMap S B c ij.1 ij.2 u) ∂parameterMeasure) := by
  have hfin : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance
  have hi (ij : ι×ι) : Integrable G (ENNReal.ofReal
      (loadedPairWeight S c.val c.property.1 ij.1 ij.2) •
        parameterMeasure.map (ringPairParameterMap S B c ij.1 ij.2)) := by
    let μ := parameterMeasure.map (ringPairParameterMap S B c ij.1 ij.2)
    have hμ : IsFiniteMeasure μ := by unfold μ; infer_instance
    exact ((integrable_const (μ:=μ) C).mono' hG.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)).smul_measure ENNReal.ofReal_ne_top
  rw [ring_pair_sampling_exact_measure,integral_finsetSum_measure (fun ij _ => hi ij)]
  apply Finset.sum_congr rfl
  intro ij _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (loadedPairWeight_nonneg _ _ _ _ _),smul_eq_mul]
  rw [integral_map (ringPairParameterMap_measurable S B c ij.1 ij.2).aemeasurable
    hG.aestronglyMeasurable]

#print axioms ring_pair_sampling_exact_measure
#print axioms ring_pair_sampling_exact_integral
end SAQG.Full.Dynamics
