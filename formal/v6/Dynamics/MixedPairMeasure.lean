import Dynamics.MixedPair
import Dynamics.PairExposure
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! The physical spectrum mixed over the actual load rectangle. All
operations are on measure kernels, not measurable eigenvectors. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum
open scoped ENNReal Interval MeasureTheory BigOperators
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem parameter_probability : IsProbabilityMeasure parameterMeasure :=
  ⟨by unfold parameterMeasure
      rw [Measure.restrict_apply_univ,Real.volume_Ioc]
      norm_num⟩

abbrev ResolvedPair := (ℝ×ℝ)×ℝ

def pairSamplingKernel (S : SpectralPort ι) (B : ℝ) : Kernel (LoadRange B) ResolvedPair :=
  ((loadedLevelKernel S B).prod (loadedLevelKernel S B)).prod
    (Kernel.const (LoadRange B) parameterMeasure)

instance pairSamplingKernel_markov (S : SpectralPort ι) (B : ℝ) :
    IsMarkovKernel (pairSamplingKernel S B) := by
  have := parameter_probability
  unfold pairSamplingKernel
  infer_instance

def massSquaredMix (q : ResolvedPair) : ℝ := mix q.2 q.1.1 q.1.2

def resolvedPole (q : ResolvedPair) : ℝ := massSquaredMix q / parameterFraction q.2

/-- The lower cutoff merely extends the known support bound outside the
physical support. The exact equality below removes it on physical loads. -/
def boundedPairDensity (δ : ℝ) (q : ResolvedPair) : ENNReal :=
  ENNReal.ofReal ((max δ (massSquaredMix q))⁻¹)

theorem resolvedPole_measurable : Measurable resolvedPole := by
  unfold resolvedPole massSquaredMix mix parameterFraction
  fun_prop

theorem boundedPairDensity_measurable (δ : ℝ) : Measurable (boundedPairDensity δ) := by
  unfold boundedPairDensity massSquaredMix mix
  fun_prop

def weightedPairKernel (S : SpectralPort ι) (B δ : ℝ) : Kernel (LoadRange B) ResolvedPair :=
  (pairSamplingKernel S B).withDensity (fun _ => boundedPairDensity δ)

theorem weightedPairKernel_finite (S : SpectralPort ι) (B δ : ℝ) (hd : 0 < δ) :
    IsFiniteKernel (weightedPairKernel S B δ) := by
  unfold weightedPairKernel
  refine Kernel.isFiniteKernel_withDensity_of_bounded _ (B:=ENNReal.ofReal (δ⁻¹))
    ENNReal.ofReal_ne_top fun _ q => ?_
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ hd (le_max_left δ (massSquaredMix q)))

def resolvedPairKernel (S : SpectralPort ι) (B δ : ℝ) : Kernel (LoadRange B) ℝ :=
  (weightedPairKernel S B δ).map resolvedPole

theorem resolvedPairKernel_finite (S : SpectralPort ι) (B δ : ℝ) (hd : 0 < δ) :
    IsFiniteKernel (resolvedPairKernel S B δ) := by
  have := weightedPairKernel_finite S B δ hd
  unfold resolvedPairKernel
  infer_instance

theorem lintegral_loadedLevelLaw (S : SpectralPort ι) (B : ℝ) (c : LoadRange B)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ s, f s ∂loadedLevelLaw S B c) =
      ∑ i, ENNReal.ofReal ((loadedPort S c.val c.property.1).p i) *
        f ((loadedPort S c.val c.property.1).mass i) := by
  unfold loadedLevelLaw
  rw [lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul,lintegral_dirac' _ hf]

theorem lintegral_samplingKernel (S : SpectralPort ι) (B : ℝ) (c : LoadRange B)
    (f : ResolvedPair → ENNReal) (hf : Measurable f) :
    (∫⁻ q, f q ∂pairSamplingKernel S B c) =
      ∑ ij : ι×ι, ENNReal.ofReal (loadedPairWeight S c.val c.property.1 ij.1 ij.2) *
        (∫⁻ u, f (((loadedPort S c.val c.property.1).mass ij.1,
          (loadedPort S c.val c.property.1).mass ij.2),u) ∂parameterMeasure) := by
  let P := loadedPort S c.val c.property.1
  let K := loadedLevelKernel S B
  have hProb := loadedLevelLaw_probability S B c
  have hm : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance
  let F : (ℝ×ℝ) → ENNReal := fun ij => ∫⁻ u, f (ij,u) ∂parameterMeasure
  have hF : Measurable F := hf.lintegral_prod_right'
  change (∫⁻ q, f q ∂((K.prod K).prod (Kernel.const (LoadRange B) parameterMeasure)) c) = _
  have hP := parameter_probability
  rw [Kernel.lintegral_prod _ _ _ hf]
  simp only [Kernel.const_apply]
  change (∫⁻ ij, F ij ∂K.prod K c) = _
  rw [Kernel.lintegral_prod _ _ _ hF, Fintype.sum_prod_type]
  change (∫⁻ i, ∫⁻ j, F (i,j) ∂loadedLevelLaw S B c ∂loadedLevelLaw S B c) = _
  have H : Measurable (fun i => ∫⁻ j, F (i,j) ∂loadedLevelLaw S B c) := hF.lintegral_prod_right'
  rw [lintegral_loadedLevelLaw _ _ _ _ H]
  apply Finset.sum_congr rfl
  intro i _
  have hFi : Measurable (fun j => F (P.mass i,j)) := hF.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_loadedLevelLaw _ _ _ _ hFi,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold loadedPairWeight
  rw [ENNReal.ofReal_mul (P.p_nonneg i),mul_assoc]

/-- Each conditional measure is exactly the previously checked sum over
the physical fixed-exposure ordered pairs. -/
theorem resolvedPairKernel_exact (S : SpectralPort ι) (B δ : ℝ) (c : LoadRange B)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    resolvedPairKernel S B δ c = (loadedFixedMeasure S c.val δ c.property.1 hd hg).mu := by
  ext A hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
  let g : ℝ → ENNReal := A.indicator 1
  have hG : Measurable g := measurable_const.indicator hA
  let P := loadedPort S c.val c.property.1
  have H : Measurable (Function.uncurry (fun (_ : LoadRange B) => boundedPairDensity δ)) :=
    (boundedPairDensity_measurable δ).comp measurable_snd
  change (∫⁻ s, g s ∂resolvedPairKernel S B δ c) = ∫⁻ s, g s ∂(∑ ij : ι×ι,
    (loadedSingleMeasure S c.val c.property.1 ij.1 ij.2).mu)
  unfold resolvedPairKernel weightedPairKernel
  have hG' : Measurable (fun q => g (resolvedPole q)) := hG.comp resolvedPole_measurable
  rw [Kernel.map_apply _ resolvedPole_measurable,lintegral_map hG resolvedPole_measurable,
    Kernel.withDensity_apply _ H,
    lintegral_withDensity_eq_lintegral_mul _ (boundedPairDensity_measurable δ) hG',
    lintegral_samplingKernel _ _ _ _ ((boundedPairDensity_measurable δ).mul hG'),
    lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun ij _ => ?_
  let W := loadedPairWeight S c.val c.property.1 ij.1 ij.2
  let m := loadedPairMass S c.val c.property.1 ij.1
  let n := loadedPairMass S c.val c.property.1 ij.2
  have hW := loadedPairWeight_nonneg S c.val c.property.1 ij.1 ij.2
  have hm : m^2 = P.mass ij.1 := loadedPairMass_sq S c.val c.property.1 ij.1
  have hn : n^2 = P.mass ij.2 := loadedPairMass_sq S c.val c.property.1 ij.2
  have hGM : Measurable (fun u => g (pairPole m n u)) := hG.comp (pair_pole_measurable m n)
  change ENNReal.ofReal W * (∫⁻ u, boundedPairDensity δ ((P.mass ij.1,P.mass ij.2),u) *
      g (resolvedPole ((P.mass ij.1,P.mass ij.2),u)) ∂parameterMeasure) =
    ∫⁻ s, g s ∂pairSpectrumMeasure m n W
  unfold pairSpectrumMeasure pairParameterMass
  rw [lintegral_map hG (pair_pole_measurable m n),
    lintegral_withDensity_eq_lintegral_mul _ (pair_density_measurable m n W) hGM,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [parameter_ae] with u hu
  have hm' : δ ≤ m^2 := hm.symm ▸ loaded_gap S c.val δ c.property.1 hg ij.1
  have hn' : δ ≤ n^2 := hn.symm ▸ loaded_gap S c.val δ c.property.1 hg ij.2
  have hL := pairParameter_floor m n δ u hm' hn' ⟨hu.1.le,hu.2.le⟩
  simp only [Pi.mul_apply,pairWeightDensity,boundedPairDensity,resolvedPole,massSquaredMix,← hm,← hn]
  change ENNReal.ofReal W * (ENNReal.ofReal ((max δ (pairParameter m n u))⁻¹) * g (pairPole m n u)) =
    ENNReal.ofReal (W/pairParameter m n u) * g (pairPole m n u)
  rw [max_eq_right hL,← mul_assoc,← ENNReal.ofReal_mul (show 0 ≤ W from hW),div_eq_mul_inv]

def clippedLoad (x B : ℝ) (hB : 0 ≤ B) (q : ℝ×ℝ) : LoadRange B :=
  ⟨max 0 (min B (x+q.1+q.2)),le_max_left _ _,
    max_le hB (min_le_left _ _)⟩

theorem clippedLoad_measurable (x B : ℝ) (hB : 0 ≤ B) : Measurable (clippedLoad x B hB) := by
  unfold clippedLoad
  fun_prop

def exposurePairKernel (S : SpectralPort ι) (x a b δ : ℝ) : Kernel (ℝ×ℝ) ℝ :=
  (resolvedPairKernel S (max 0 (x+a+b)) δ).comap
    (clippedLoad x (max 0 (x+a+b)) (le_max_left _ _))
    (clippedLoad_measurable x (max 0 (x+a+b)) (le_max_left _ _))

theorem exposurePairKernel_finite (S : SpectralPort ι) (x a b δ : ℝ) (hd : 0 < δ) :
    IsFiniteKernel (exposurePairKernel S x a b δ) := by
  have := resolvedPairKernel_finite S (max 0 (x+a+b)) δ hd
  unfold exposurePairKernel
  infer_instance

theorem exposurePairKernel_exact (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (q : ℝ×ℝ)
    (hu : q.1 ∈ Ioc 0 a) (hv : q.2 ∈ Ioc 0 b) :
    exposurePairKernel S x a b δ q =
      (loadedFixedMeasure S (x+q.1+q.2) δ (by linarith [hu.1,hv.1]) hd hg).mu := by
  unfold exposurePairKernel
  rw [Kernel.comap_apply,resolvedPairKernel_exact _ _ _ _ hd hg]
  have hl : x+q.1+q.2 ≤ max 0 (x+a+b) :=
    (show x+q.1+q.2 ≤ x+a+b by linarith [hu.2,hv.2]).trans (le_max_right _ _)
  have hh : 0 ≤ x+q.1+q.2 := by linarith [hu.1,hv.1]
  dsimp [clippedLoad]
  simp only [min_eq_right hl,max_eq_right hh]

/-- One finite positive measure on the physical squared pair frequencies,
including the exact common threshold, rather than an unjoined family. -/
def mixedExposureShearMeasure (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) : PositiveShearMeasure where
  mu := exposurePairKernel S x a b δ ∘ₘ exposureMeasure a b
  finite := by
    have := exposurePairKernel_finite S x a b δ hd
    have hfin : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
    infer_instance
  minGap := 4*δ
  gap_pos := by positivity
  gap := by
    rw [Measure.ae_comp_iff (measurableSet_Ici : MeasurableSet (Ici (4*δ)))]
    filter_upwards [exposure_support_inner a b] with q hq
    rw [exposurePairKernel_exact S x a b δ hx hd hg q hq.1 hq.2]
    exact (loadedFixedMeasure S (x+q.1+q.2) δ
      (by linarith [hq.1.1,hq.2.1]) hd hg).gap

theorem mixedExposure_response (S : SpectralPort ι) (x a b δ z : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hz : 0 ≤ z) :
    (mixedExposureShearMeasure S x a b δ hx hd hg).response z =
      ∫ q, loadedExposureResponse S x δ z hd hg q ∂exposureMeasure a b := by
  let μ := exposureMeasure a b
  let κ := exposurePairKernel S x a b δ
  have hfin : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hK := exposurePairKernel_finite S x a b δ hd
  let F := fun s : ℝ => s/(s+z)
  have hF : Measurable F := by unfold F; fun_prop
  have hI := positive_shear_response_integrable
    (mixedExposureShearMeasure S x a b δ hx hd hg) z hz
  change Integrable F (κ ∘ₘ μ) at hI
  rw [← Measure.snd_compProd] at hI
  have hIp : Integrable (fun q : (ℝ×ℝ)×ℝ => F q.2) (μ ⊗ₘ κ) :=
    (integrable_map_measure hF.aestronglyMeasurable measurable_snd.aemeasurable).1 hI
  change (∫ s, F s ∂(κ ∘ₘ μ)) = _
  rw [← Measure.snd_compProd]
  change (∫ s, F s ∂(Measure.map Prod.snd (μ ⊗ₘ κ))) = _
  rw [integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable,
    Measure.integral_compProd hIp]
  apply integral_congr_ae
  filter_upwards [exposure_support_inner a b] with q hq
  have hc : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
  unfold loadedExposureResponse
  rw [dite_eq_left hc]
  change (∫ s, F s ∂exposurePairKernel S x a b δ q) = _
  rw [exposurePairKernel_exact S x a b δ hx hd hg q hq.1 hq.2]
  rfl

theorem pairKernel_single_shear_measure (S : SpectralPort ι) (M x a b δ z : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hz : 0 ≤ z) :
    pairKernelZ S.dynamics M x a b z =
      z*(M/(32*Real.pi^2))*(mixedExposureShearMeasure S x a b δ hx hd hg).response z := by
  rw [loaded_exposure_response S M x a b δ z hx hd hg hz,
    mixedExposure_response S x a b δ z hx hd hg hz]

#print axioms resolvedPairKernel_exact
#print axioms mixedExposure_response
#print axioms pairKernel_single_shear_measure
end SAQG.Full.Dynamics
