import Release.MeasuredTimelike
import Dynamics.MixedPairBoundary

/-! Exact all-energy clamped density from the actual ordered spectral
sampler. Each unequal-mass term carries its own true threshold.
The line here is the positive clamped measure, not the released N. -/
namespace SAQG.Release.MeasuredAllTimelike
open MeasureTheory Set ProbabilityTheory SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.MeasuredTimelike
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def sampleKernel (S : SpectralPort ι) (x a b : ℝ) : Kernel (ℝ×ℝ) ResolvedPair :=
  (pairSamplingKernel S (max 0 (x+a+b))).comap
    (clippedLoad x (max 0 (x+a+b)) (le_max_left _ _))
    (clippedLoad_measurable x (max 0 (x+a+b)) (le_max_left _ _))

private instance sampleKernel_markov (S : SpectralPort ι) (x a b : ℝ) :
    IsMarkovKernel (sampleKernel S x a b) := by unfold sampleKernel; infer_instance

private theorem sampler_eq (S : SpectralPort ι) (x a b : ℝ) :
    actualSamples S x a b = (exposureMeasure a b).bind (sampleKernel S x a b) := rfl

private theorem sampler_at_load (S : SpectralPort ι) (x a b : ℝ) (q : ℝ×ℝ)
    (hu : q.1 ∈ Ioc 0 a) (hv : q.2 ∈ Ioc 0 b) (g : ResolvedPair → ℝ≥0∞)
    (hg : Measurable g) (hc : 0 ≤ x+q.1+q.2) :
    (∫⁻ ξ, g ξ ∂sampleKernel S x a b q) =
      ∑ ij : ι×ι, ENNReal.ofReal (loadedPairWeight S (x+q.1+q.2) hc ij.1 ij.2) *
        ∫⁻ u, g (((loadedPort S (x+q.1+q.2) hc).mass ij.1,
          (loadedPort S (x+q.1+q.2) hc).mass ij.2),u) ∂parameterMeasure := by
  let B := max 0 (x+a+b)
  have hl : x+q.1+q.2 ≤ B :=
    (show x+q.1+q.2 ≤ x+a+b by linarith [hu.2,hv.2]).trans (le_max_right _ _)
  have hq : clippedLoad x B (le_max_left _ _) q = (⟨x+q.1+q.2,hc,hl⟩ : LoadRange B) := by
    apply Subtype.ext
    exact (congrArg (max 0) (min_eq_right hl)).trans (max_eq_right hc)
  unfold sampleKernel
  rw [Kernel.comap_apply]
  change (∫⁻ ξ, g ξ ∂pairSamplingKernel S B (clippedLoad x B (le_max_left _ _) q)) = _
  rw [hq,lintegral_samplingKernel S B _ g hg]

/-- Measurable fixed-branch density including its literal threshold.
Unlike the high-energy representative no common threshold is imposed. -/
def physicalPairDensity (s : ℝ) (ξ : ResolvedPair) : ℝ≥0∞ :=
  let m := Real.sqrt ξ.1.1
  let n := Real.sqrt ξ.1.2
  if (m+n)^2<s then 2*oneBranchPairDensity m n 1 s else 0

theorem physicalPairDensity_measurable :
    Measurable (Function.uncurry physicalPairDensity) := by
  unfold Function.uncurry physicalPairDensity oneBranchPairDensity pairDiscriminant
  apply Measurable.ite
  · exact measurableSet_lt (by fun_prop) measurable_fst
  · fun_prop
  · exact measurable_const

private theorem fixed_pair_density (m n W : ℝ) (hm : 0 < m) (hn : 0 < n) (hW : 0 ≤ W)
    (g : ℝ → ℝ≥0∞) (hG : Measurable g) :
    (∫⁻ s, g s ∂pairSpectrumMeasure m n W) =
      ENNReal.ofReal W * ∫⁻ s, physicalPairDensity s ((m^2,n^2),0)*g s := by
  rw [pair_spectrum_density m n W hm hn,
    lintegral_withDensity_eq_lintegral_mul _ (show Measurable (fun s : ℝ =>
      2*oneBranchPairDensity m n W s) from measurable_const.mul (one_branch_pair_density_measurable m n W)) hG,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro s
  unfold physicalPairDensity
  rw [Real.sqrt_sq hm.le,Real.sqrt_sq hn.le]
  by_cases hs : (m+n)^2 < s
  · rw [ite_eq_left hs,indicator_of_mem hs]
    change (2*oneBranchPairDensity m n W s)*g s =
      ENNReal.ofReal W*((2*oneBranchPairDensity m n 1 s)*g s)
    have h := (show ENNReal.ofReal W*(2*oneBranchPairDensity m n 1 s) =
        2*oneBranchPairDensity m n W s by
      unfold oneBranchPairDensity
      rw [mul_left_comm,← ENNReal.ofReal_mul hW]
      congr 2
      ring)
    rw [← mul_assoc,h]
  · rw [ite_eq_right hs,indicator_of_notMem hs,zero_mul,mul_zero]

private theorem fixed_exposure_density (S : SpectralPort ι) {c δ : ℝ}
    (hc : 0 ≤ c) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (g : ℝ → ℝ≥0∞) (hG : Measurable g) :
    (∫⁻ s, g s ∂(loadedFixedMeasure S c δ hc hd hg).mu) =
      ∑ ij : ι×ι, ENNReal.ofReal (loadedPairWeight S c hc ij.1 ij.2) *
        ∫⁻ s, physicalPairDensity s (((loadedPort S c hc).mass ij.1,
          (loadedPort S c hc).mass ij.2),0)*g s := by
  change (∫⁻ s, g s ∂(∑ ij : ι×ι, (loadedSingleMeasure S c hc ij.1 ij.2).mu)) = _
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun ij _ => ?_
  let m := loadedPairMass S c hc ij.1
  let n := loadedPairMass S c hc ij.2
  let W := loadedPairWeight S c hc ij.1 ij.2
  have hm := loadedPairMass_pos S c hc ij.1
  have hn := loadedPairMass_pos S c hc ij.2
  have hW := loadedPairWeight_nonneg S c hc ij.1 ij.2
  have hmE : m^2 = (loadedPort S c hc).mass ij.1 := loadedPairMass_sq S c hc ij.1
  have hnE : n^2 = (loadedPort S c hc).mass ij.2 := loadedPairMass_sq S c hc ij.2
  change (∫⁻ s, g s ∂pairSpectrumMeasure m n W) =
    ENNReal.ofReal W * ∫⁻ s, physicalPairDensity s (((loadedPort S c hc).mass ij.1,
      (loadedPort S c hc).mass ij.2),0)*g s
  rw [← hmE,← hnE]
  exact fixed_pair_density m n W hm hn hW g hG

def actualClampedDensityENNReal (S : SpectralPort ι) (x a b s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, physicalPairDensity s ξ ∂actualSamples S x a b

private instance sampler_finite (S : SpectralPort ι) (x a b : ℝ) :
    IsFiniteMeasure (actualSamples S x a b) := by
  have hF : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  rw [sampler_eq]
  infer_instance

theorem actualClampedDensity_measurable (S : SpectralPort ι) (x a b : ℝ) :
    Measurable (actualClampedDensityENNReal S x a b) :=
  physicalPairDensity_measurable.lintegral_prod_right'

/-- All true pair thresholds and residues in the genuine exposure
mixture, tested against any positive Borel function. -/
theorem actual_mixed_density_integral (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (g : ℝ → ℝ≥0∞) (hG : Measurable g) :
    (∫⁻ s, g s ∂(mixedExposureShearMeasure S x a b δ hx hd hg).mu) =
      ∫⁻ s, actualClampedDensityENNReal S x a b s*g s := by
  let μ := exposureMeasure a b
  let κ := exposurePairKernel S x a b δ
  let J (ξ : ResolvedPair) (s : ℝ) := physicalPairDensity s ξ*g s
  have hμ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hJ : Measurable (Function.uncurry J) :=
    (physicalPairDensity_measurable.comp (measurable_snd.prodMk measurable_fst)).mul
      (hG.comp measurable_snd)
  have hJint : Measurable (fun ξ => ∫⁻ s, J ξ s) := hJ.lintegral_prod_right'
  have hSwap : Measurable (fun p : ℝ×ResolvedPair => J p.2 p.1) :=
    hJ.comp (measurable_snd.prodMk measurable_fst)
  change (∫⁻ s, g s ∂(μ.bind κ)) =
    ∫⁻ s, (∫⁻ ξ, physicalPairDensity s ξ ∂actualSamples S x a b)*g s
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hG.aemeasurable]
  have hmul (s : ℝ) :
      (∫⁻ ξ, physicalPairDensity s ξ ∂actualSamples S x a b)*g s =
        ∫⁻ ξ, physicalPairDensity s ξ*g s ∂actualSamples S x a b :=
    (lintegral_mul_const (g s) (physicalPairDensity_measurable.comp
      (measurable_const.prodMk measurable_id))).symm
  simp_rw [hmul]
  change (∫⁻ q, ∫⁻ s, g s ∂κ q ∂μ) =
    ∫⁻ s, ∫⁻ ξ, J ξ s ∂actualSamples S x a b
  rw [lintegral_lintegral_swap hSwap.aemeasurable]
  rw [sampler_eq S x a b]
  change (∫⁻ q, ∫⁻ s, g s ∂κ q ∂μ) =
    ∫⁻ ξ, (∫⁻ s, J ξ s) ∂(μ.bind (sampleKernel S x a b))
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hJint.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [exposure_support_inner a b] with q hq
  have hc : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
  change (∫⁻ s, g s ∂exposurePairKernel S x a b δ q) =
    ∫⁻ ξ, (∫⁻ s, J ξ s) ∂sampleKernel S x a b q
  rw [exposurePairKernel_exact S x a b δ hx hd hg q hq.1 hq.2,
    fixed_exposure_density S hc hd hg g hG,
    sampler_at_load S x a b q hq.1 hq.2 _ hJint hc]
  apply Finset.sum_congr rfl
  intro ij _
  congr 1
  have hEq (u : ℝ) : (∫⁻ s, J (((loadedPort S (x+q.1+q.2) hc).mass ij.1,
      (loadedPort S (x+q.1+q.2) hc).mass ij.2),u) s) =
    ∫⁻ s, physicalPairDensity s (((loadedPort S (x+q.1+q.2) hc).mass ij.1,
      (loadedPort S (x+q.1+q.2) hc).mass ij.2),0)*g s := rfl
  simp_rw [hEq,lintegral_const,parameter_probability.measure_univ,mul_one]

theorem actual_mixed_measure_density (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    (mixedExposureShearMeasure S x a b δ hx hd hg).mu =
      volume.withDensity (actualClampedDensityENNReal S x a b) := by
  ext A hA
  let g : ℝ → ℝ≥0∞ := A.indicator 1
  have hG : Measurable g := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA,actual_mixed_density_integral S x a b δ hx hd hg _ hG,
    withDensity_apply _ hA,← lintegral_indicator hA]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ A <;> simp [g,hs]

/-- With the actual loaded pair thresholds bounded below by (s), the
genuine clamped mixed measure is supported strictly above (s)
almost everywhere.  No assumption on the released spectrum is used. -/
theorem actual_clamped_support_from_pair_edges (S : SpectralPort ι) (x a b δ s : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hEdge : ∀ q : ℝ×ℝ, q.1 ∈ Ioc 0 a → q.2 ∈ Ioc 0 b →
      ∀ hc : 0 ≤ x+q.1+q.2, ∀ i j,
        s ≤ (loadedPairMass S (x+q.1+q.2) hc i+
            loadedPairMass S (x+q.1+q.2) hc j)^2) :
    ∀ᵐ y ∂(mixedExposureShearMeasure S x a b δ hx hd hg).mu, s < y := by
  rw [ae_iff]
  simp only [not_lt]
  change ((exposureMeasure a b).bind (exposurePairKernel S x a b δ)) (Iic s) = 0
  rw [Measure.bind_apply measurableSet_Iic (Kernel.aemeasurable _)]
  have h : ∀ᵐ q ∂exposureMeasure a b, exposurePairKernel S x a b δ q (Iic s) = 0 := by
    filter_upwards [exposure_support_inner a b] with q hq
    have hc : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
    rw [exposurePairKernel_exact S x a b δ hx hd hg q hq.1 hq.2]
    change (∑ ij : ι×ι, (loadedSingleMeasure S (x+q.1+q.2) hc ij.1 ij.2).mu) (Iic s) = 0
    rw [← Measure.sum_fintype,Measure.sum_apply _ measurableSet_Iic]
    apply tsum_eq_zero_iff.mpr
    intro ij
    let m := loadedPairMass S (x+q.1+q.2) hc ij.1
    let n := loadedPairMass S (x+q.1+q.2) hc ij.2
    let W := loadedPairWeight S (x+q.1+q.2) hc ij.1 ij.2
    change pairSpectrumMeasure m n W (Iic s) = 0
    have hm := loadedPairMass_pos S (x+q.1+q.2) hc ij.1
    have hn := loadedPairMass_pos S (x+q.1+q.2) hc ij.2
    rw [pair_spectrum_density m n W hm hn,withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    have hnil : Iic s ∩ Ioi ((m+n)^2) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro y hy
      exact not_lt_of_ge (hy.1.trans (hEdge q hq.1 hq.2 hc ij.1 ij.2)) hy.2
    simp [hnil]
  rw [lintegral_congr_ae h,lintegral_zero]

#print axioms actual_clamped_support_from_pair_edges


/-- This pointwise chosen unequal-mass mixture is the actual clamped
Radon–Nikodym representative almost everywhere. -/
theorem actual_mixed_density_representative (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    (fun s => (actualClampedDensityENNReal S x a b s).toReal) =ᵐ[volume]
      spectralDensity (mixedExposureShearMeasure S x a b δ hx hd hg) := by
  let Q := mixedExposureShearMeasure S x a b δ hx hd hg
  have h : Q.mu.rnDeriv volume =ᵐ[volume] actualClampedDensityENNReal S x a b := by
    unfold Q
    rw [actual_mixed_measure_density S x a b δ hx hd hg]
    exact Measure.rnDeriv_withDensity _ (actualClampedDensity_measurable S x a b)
  exact h.symm.mono fun _ h => congrArg ENNReal.toReal h

#print axioms actual_mixed_density_representative

#print axioms actual_mixed_density_integral
#print axioms actual_mixed_measure_density

end
end SAQG.Release.MeasuredAllTimelike
