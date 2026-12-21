import Release.MixedKernelLog
import Release.Boundary
import Dynamics.PairDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! The clamped high-timelike spectrum of the actual ordered-pair load
mixture. The cutoff is strictly above every loaded threshold. The
representative is defined by a measurable Markov mixture, not by choosing
measurable eigenvectors. -/
namespace SAQG.Release.MeasuredTimelike
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum SAQG.Full.Dynamics
open scoped Topology ENNReal BigOperators MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def exposureSamples (S : SpectralPort ι) (x a b : ℝ) : Kernel (ℝ×ℝ) ResolvedPair :=
  (pairSamplingKernel S (max 0 (x+a+b))).comap
    (clippedLoad x (max 0 (x+a+b)) (le_max_left _ _))
    (clippedLoad_measurable x (max 0 (x+a+b)) (le_max_left _ _))

private instance exposureSamples_markov (S : SpectralPort ι) (x a b : ℝ) :
    IsMarkovKernel (exposureSamples S x a b) := by unfold exposureSamples; infer_instance

/-- The actual mixed probability sampler, before multiplying by the pair
weight and pushing to its squared pole. Its total mass is the load area. -/
def actualSamples (S : SpectralPort ι) (x a b : ℝ) : Measure ResolvedPair :=
  exposureSamples S x a b ∘ₘ exposureMeasure a b

private instance actualSamples_finite (S : SpectralPort ι) (x a b : ℝ) :
    IsFiniteMeasure (actualSamples S x a b) := by
  have : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  unfold actualSamples
  infer_instance

theorem actualSamples_area (S : SpectralPort ι) (x a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (actualSamples S x a b).real univ = a*b := by
  unfold actualSamples Measure.real
  rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
  simp only [measure_univ,lintegral_one]
  unfold exposureMeasure
  rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
    Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]

private theorem local_sample_integral (S : SpectralPort ι) (x a b : ℝ) (q : ℝ×ℝ) (hu : q.1 ∈ Ioc 0 a) (hv : q.2 ∈ Ioc 0 b)
    (g : ResolvedPair → ℝ≥0∞) (hg : Measurable g)
    (hc : 0 ≤ x+q.1+q.2) :
    (∫⁻ ξ, g ξ ∂exposureSamples S x a b q) =
      ∑ ij : ι×ι, ENNReal.ofReal (loadedPairWeight S (x+q.1+q.2) hc ij.1 ij.2) *
        ∫⁻ u, g (((loadedPort S (x+q.1+q.2) hc).mass ij.1,
          (loadedPort S (x+q.1+q.2) hc).mass ij.2),u) ∂parameterMeasure := by
  let B := max 0 (x+a+b)
  have hl : x+q.1+q.2 ≤ B :=
    (show x+q.1+q.2 ≤ x+a+b by linarith [hu.2,hv.2]).trans (le_max_right _ _)
  have hq : clippedLoad x B (le_max_left _ _) q = (⟨x+q.1+q.2,hc,hl⟩ : LoadRange B) := by
    apply Subtype.ext
    exact (congrArg (max 0) (min_eq_right hl)).trans (max_eq_right hc)
  unfold exposureSamples
  rw [Kernel.comap_apply]
  change (∫⁻ ξ, g ξ ∂pairSamplingKernel S B (clippedLoad x B (le_max_left _ _) q)) = _
  rw [hq,lintegral_samplingKernel S B _ g hg]

/-- Clamp only outside the proven common square-mass cap. This makes every
sampling kernel integrand jointly measurable and bounded on the tail. -/
def boundedMass (U y : ℝ) : ℝ := Real.sqrt (min U (max 0 y))

private theorem boundedMass_nonneg (U y : ℝ) : 0 ≤ boundedMass U y := Real.sqrt_nonneg _

private theorem boundedMass_sq_le {U : ℝ} (hU : 0 ≤ U) (y : ℝ) :
    (boundedMass U y)^2 ≤ U := by
  unfold boundedMass
  rw [Real.sq_sqrt (le_min hU (le_max_left _ _))]
  exact min_le_left _ _

private theorem boundedMass_exact {U y : ℝ} (hy : 0 ≤ y) (hU : y ≤ U) :
    boundedMass U y = Real.sqrt y := by simp [boundedMass,max_eq_right hy,min_eq_right hU]

private def Tplus (U : ℝ) (ξ : ResolvedPair) : ℝ :=
  (boundedMass U ξ.1.1 + boundedMass U ξ.1.2)^2

private def Tminus (U : ℝ) (ξ : ResolvedPair) : ℝ :=
  (boundedMass U ξ.1.1 - boundedMass U ξ.1.2)^2

private theorem thresholds_le {U : ℝ} (hU : 0 ≤ U) (ξ : ResolvedPair) :
    0 ≤ Tminus U ξ ∧ Tminus U ξ ≤ Tplus U ξ ∧ Tplus U ξ ≤ 4*U := by
  have h₁ := boundedMass_sq_le hU ξ.1.1
  have h₂ := boundedMass_sq_le hU ξ.1.2
  unfold Tplus Tminus
  refine ⟨sq_nonneg _,?_,?_⟩
  · nlinarith [mul_nonneg (boundedMass_nonneg U ξ.1.1) (boundedMass_nonneg U ξ.1.2)]
  · nlinarith [sq_nonneg (boundedMass U ξ.1.1-boundedMass U ξ.1.2)]

def tailRatio (U s : ℝ) (ξ : ResolvedPair) : ℝ :=
  (Real.sqrt ((1-Tplus U ξ/s)*(1-Tminus U ξ/s)))⁻¹

private theorem ratio_measurable (U : ℝ) :
    Measurable (fun p : ℝ×ResolvedPair => tailRatio U p.1 p.2) := by
  unfold tailRatio Tplus Tminus boundedMass
  fun_prop

private theorem ratio_slice_measurable (U s : ℝ) : Measurable (tailRatio U s) := by
  change Measurable ((fun p : ℝ×ResolvedPair => tailRatio U p.1 p.2) ∘ fun ξ => (s,ξ))
  exact (ratio_measurable U).comp (measurable_const.prodMk measurable_id)

private theorem factor_bounds {U s : ℝ} (hU : 0 < U) (hs : 8*U < s) (ξ : ResolvedPair) :
    (1/2:ℝ) ≤ 1-Tplus U ξ/s ∧ 1-Tplus U ξ/s ≤ 1 ∧
    (1/2:ℝ) ≤ 1-Tminus U ξ/s ∧ 1-Tminus U ξ/s ≤ 1 := by
  have h₀ : 0 < s := by linarith
  have ⟨h₁,h₂,h₃⟩ := thresholds_le hU.le ξ
  have hp : Tplus U ξ/s ≤ 1/2 := (div_le_iff₀ h₀).2 (by linarith)
  have hm : Tminus U ξ/s ≤ 1/2 := (div_le_iff₀ h₀).2 (by linarith)
  have hp₀ := div_nonneg (h₁.trans h₂) h₀.le
  have hm₀ := div_nonneg h₁ h₀.le
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem tailRatio_bounds {U s : ℝ} (hU : 0 < U) (hs : 8*U < s) (ξ : ResolvedPair) :
    0 ≤ tailRatio U s ξ ∧ tailRatio U s ξ ≤ 2 := by
  have ⟨h₁,_,h₃,_⟩ := factor_bounds hU hs ξ
  have hA : (1/2:ℝ)^2 ≤ (1-Tplus U ξ/s)*(1-Tminus U ξ/s) := by
    rw [sq]
    exact mul_le_mul h₁ h₃ (by norm_num) (by linarith)
  have hB : (1/2:ℝ) ≤ Real.sqrt ((1-Tplus U ξ/s)*(1-Tminus U ξ/s)) :=
    (Real.le_sqrt (by norm_num) (by nlinarith)).2 hA
  constructor
  · exact inv_nonneg.mpr (by linarith)
  · unfold tailRatio
    calc
      _ ≤ ((1/2:ℝ))⁻¹ := inv_anti₀ (by norm_num) hB
      _ = 2 := by norm_num

private theorem tailRatio_continuousAt {U s : ℝ} (hU : 0 < U) (hs : 8*U < s) (ξ : ResolvedPair) :
    ContinuousAt (fun y => tailRatio U y ξ) s := by
  have hn : s ≠ 0 := (by linarith : 0 < s).ne'
  have ⟨ha,_,hb,_⟩ := factor_bounds hU hs ξ
  have hp : 0 < (1-Tplus U ξ/s)*(1-Tminus U ξ/s) := mul_pos (by linarith) (by linarith)
  have hA : ContinuousAt (fun y : ℝ => 1-Tplus U ξ/y) s :=
    continuousAt_const.sub (continuousAt_const.div continuousAt_id hn)
  have hB : ContinuousAt (fun y : ℝ => 1-Tminus U ξ/y) s :=
    continuousAt_const.sub (continuousAt_const.div continuousAt_id hn)
  exact (Real.continuous_sqrt.continuousAt.comp (hA.mul hB)).inv₀ (Real.sqrt_pos.2 hp).ne'

private theorem tailRatio_limit (U : ℝ) (ξ : ResolvedPair) :
    Tendsto (fun s => tailRatio U s ξ) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x:=Tplus U ξ)).div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hb := (tendsto_const_nhds (x:=Tminus U ξ)).div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub ht).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub hb)
  have hs := (Real.continuous_sqrt.continuousAt.tendsto.comp h).inv₀ (by norm_num)
  change Tendsto (fun s => (Real.sqrt ((1-Tplus U ξ/s)*(1-Tminus U ξ/s)))⁻¹) atTop (𝓝 1)
  simpa [Function.comp_def] using hs

/-- Exact density summand above all thresholds (zero below the chosen cutoff). -/
def highPairDensity (U s : ℝ) (ξ : ResolvedPair) : ℝ≥0∞ :=
  if 8*U < s then 2*oneBranchPairDensity (boundedMass U ξ.1.1) (boundedMass U ξ.1.2) 1 s else 0

private theorem highPairDensity_measurable (U : ℝ) :
    Measurable (fun p : ℝ×ResolvedPair => highPairDensity U p.1 p.2) := by
  unfold highPairDensity
  apply Measurable.ite ((measurableSet_Ioi : MeasurableSet (Ioi (8*U))).preimage measurable_fst)
  · unfold oneBranchPairDensity pairDiscriminant boundedMass
    fun_prop
  · exact measurable_const

private theorem highPairDensity_ratio {U s : ℝ} (hU : 0 < U) (hs : 8*U < s) (ξ : ResolvedPair) :
    highPairDensity U s ξ = ENNReal.ofReal (2*tailRatio U s ξ/s^2) := by
  have hs₀ : 0 < s := by linarith
  have base : 0 ≤ (1-Tplus U ξ/s)*(1-Tminus U ξ/s) := by
    have ⟨ha,_,hb,_⟩ := factor_bounds hU hs ξ
    exact mul_nonneg (by linarith) (by linarith)
  have he : (s-Tplus U ξ)*(s-Tminus U ξ) =
      s^2*((1-Tplus U ξ/s)*(1-Tminus U ξ/s)) := by
    field_simp [hs₀.ne']
  have hS : Real.sqrt (pairDiscriminant (boundedMass U ξ.1.1) (boundedMass U ξ.1.2) s) =
      s*Real.sqrt ((1-Tplus U ξ/s)*(1-Tminus U ξ/s)) := by
    change Real.sqrt ((s-Tplus U ξ)*(s-Tminus U ξ)) = _
    rw [he,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs₀.le]
  rw [highPairDensity,ite_eq_left hs,oneBranchPairDensity,hS,← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
  unfold tailRatio
  congr 1
  ring

def highDensityENNReal (U : ℝ) (μ : Measure ResolvedPair) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, highPairDensity U s ξ ∂μ

theorem highDensity_measurable (U : ℝ) (μ : Measure ResolvedPair) [SFinite μ] :
    Measurable (highDensityENNReal U μ) :=
  (highPairDensity_measurable U).lintegral_prod_right'

/-- The ordinary real representative of s² times the clamped measure
density, cut strictly above all loaded thresholds. -/
def highWeight (U : ℝ) (μ : Measure ResolvedPair) (s : ℝ) : ℝ :=
  if 8*U < s then 2*∫ ξ, tailRatio U s ξ ∂μ else 0

theorem highWeight_measurable (U : ℝ) (μ : Measure ResolvedPair) [SFinite μ] :
    Measurable (highWeight U μ) := by
  apply Measurable.ite (measurableSet_Ioi : MeasurableSet (Ioi (8*U)))
  · exact measurable_const.mul (ratio_measurable U).stronglyMeasurable.integral_prod_right'.measurable
  · exact measurable_const

theorem highWeight_eq_density {U : ℝ} (hU : 0 < U)
    (μ : Measure ResolvedPair) [IsFiniteMeasure μ] (s : ℝ) :
    highDensityENNReal U μ s = ENNReal.ofReal (highWeight U μ s/s^2) := by
  unfold highDensityENNReal highWeight
  by_cases hs : 8*U < s
  · rw [ite_eq_left hs]
    simp_rw [highPairDensity_ratio hU hs]
    have hr : Measurable (tailRatio U s) := ratio_slice_measurable U s
    have hi : Integrable (tailRatio U s) μ := by
      apply Integrable.of_bound hr.aestronglyMeasurable 2
      exact ae_of_all μ (fun ξ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (tailRatio_bounds hU hs ξ).1]
        exact (tailRatio_bounds hU hs ξ).2)
    have h : (fun ξ => 2*tailRatio U s ξ/s^2) = fun ξ => (2/s^2)*tailRatio U s ξ := by
      funext ξ
      ring
    have hE : (fun ξ => ENNReal.ofReal (2*tailRatio U s ξ/s^2)) =
        fun ξ => ENNReal.ofReal ((2/s^2)*tailRatio U s ξ) :=
      funext (fun ξ => congrArg ENNReal.ofReal (congrFun h ξ))
    rw [hE,← ofReal_integral_eq_lintegral_ofReal (hi.const_mul (2/s^2))
      (ae_of_all μ (fun ξ => mul_nonneg (by positivity) (tailRatio_bounds hU hs ξ).1)),
      integral_const_mul]
    congr 1
    ring
  · simp [hs,highPairDensity]

private theorem weighted_pointwise_recovery {U s m n W : ℝ} (_hU : 0 < U) (hs : 8*U < s)
    (hm : 0 < m) (hn : 0 < n) (hmU : m^2 ≤ U) (hnU : n^2 ≤ U)
    (hW : 0 ≤ W) (u : ℝ) :
    ENNReal.ofReal W * highPairDensity U s ((m^2,n^2),u) =
      2*oneBranchPairDensity m n W s := by
  rw [highPairDensity,ite_eq_left hs,boundedMass_exact (sq_nonneg m) hmU,
    boundedMass_exact (sq_nonneg n) hnU,Real.sqrt_sq hm.le,Real.sqrt_sq hn.le]
  unfold oneBranchPairDensity
  rw [mul_left_comm,← ENNReal.ofReal_mul hW]
  congr 2
  ring

private theorem high_above_pair_threshold {U m n s : ℝ} (hs : 8*U < s) (hU : 0 < U)
    (hmU : m^2 ≤ U) (hnU : n^2 ≤ U) :
    (m+n)^2 < s := by
  nlinarith [sq_nonneg (m-n)]

private theorem fixed_tail_integral (S : SpectralPort ι) {c δ U : ℝ}
    (hc : 0 ≤ c) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hU : 0 < U)
    (hcap : ∀ i, (loadedPort S c hc).mass i ≤ U)
    (g : ℝ → ℝ≥0∞) (hG : Measurable g) (gzero : ∀ s, s ≤ 8*U → g s = 0) :
    (∫⁻ s, g s ∂(loadedFixedMeasure S c δ hc hd hg).mu) =
      ∑ ij : ι×ι, ENNReal.ofReal (loadedPairWeight S c hc ij.1 ij.2) *
        ∫⁻ s, highPairDensity U s (((loadedPort S c hc).mass ij.1,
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
  have hmU : m^2 ≤ U := hmE.symm ▸ hcap ij.1
  have hnU : n^2 ≤ U := hnE.symm ▸ hcap ij.2
  change (∫⁻ s, g s ∂pairSpectrumMeasure m n W) =
    ENNReal.ofReal W * ∫⁻ s, highPairDensity U s (((loadedPort S c hc).mass ij.1,
      (loadedPort S c hc).mass ij.2),0)*g s
  rw [← hmE,← hnE,pair_spectrum_density m n W hm hn,
    lintegral_withDensity_eq_lintegral_mul _ (show Measurable (fun s : ℝ =>
      2*oneBranchPairDensity m n W s) from measurable_const.mul (one_branch_pair_density_measurable m n W)) hG,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro s
  by_cases hs : 8*U < s
  · rw [indicator_of_mem (high_above_pair_threshold hs hU hmU hnU),
      ← mul_assoc, weighted_pointwise_recovery hU hs hm hn hmU hnU hW 0]
    rfl
  · have h0 := gzero s (le_of_not_gt hs)
    simp [h0]

/-- Equality of the actual high-energy restricted clamped measure to the
explicit measurable density. Test functions are arbitrary positive Borel
functions vanishing outside the high interval. -/
theorem mixed_tail_integral (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (g : ℝ → ℝ≥0∞) (hG : Measurable g) :
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    (∀ s, s ≤ 8*U → g s = 0) →
    (∫⁻ s, g s ∂(mixedExposureShearMeasure S x a b δ hx hd hg).mu) =
      ∫⁻ s, highDensityENNReal U (actualSamples S x a b) s*g s := by
  intro U gz
  let μ := exposureMeasure a b
  let κ := exposurePairKernel S x a b δ
  let J (ξ : ResolvedPair) (s : ℝ) := highPairDensity U s ξ*g s
  have hMU : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hJ : Measurable (Function.uncurry J) :=
    ((highPairDensity_measurable U).comp (measurable_snd.prodMk measurable_fst)).mul
      (hG.comp measurable_snd)
  have hJint : Measurable (fun ξ => ∫⁻ s, J ξ s) := hJ.lintegral_prod_right'
  have hSwap : Measurable (fun p : ℝ×ResolvedPair => J p.2 p.1) :=
    hJ.comp (measurable_snd.prodMk measurable_fst)
  change (∫⁻ s, g s ∂(μ.bind κ)) =
    ∫⁻ s, (∫⁻ ξ, highPairDensity U s ξ ∂actualSamples S x a b)*g s
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hG.aemeasurable]
  have hmul (s : ℝ) :
      (∫⁻ ξ, highPairDensity U s ξ ∂actualSamples S x a b)*g s =
        ∫⁻ ξ, highPairDensity U s ξ*g s ∂actualSamples S x a b :=
    (lintegral_mul_const (g s) ((highPairDensity_measurable U).comp
      (measurable_const.prodMk measurable_id))).symm
  simp_rw [hmul]
  change (∫⁻ q, ∫⁻ s, g s ∂κ q ∂μ) =
    ∫⁻ s, ∫⁻ ξ, J ξ s ∂actualSamples S x a b
  rw [lintegral_lintegral_swap hSwap.aemeasurable]
  change (∫⁻ q, ∫⁻ s, g s ∂κ q ∂μ) =
    ∫⁻ ξ, (∫⁻ s, J ξ s) ∂(μ.bind (exposureSamples S x a b))
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hJint.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [exposure_support_inner a b] with q hq
  have hc : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
  have hB : x+q.1+q.2 ≤ x+a+b := by linarith [hq.1.2,hq.2.2]
  have hsum : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU : 0 < U := by unfold U MixedKernelLog.ceilingMass; linarith
  have hcap i : (loadedPort S (x+q.1+q.2) hc).mass i ≤ U :=
    MixedKernelLog.loaded_eigenvalue_ceiling S hc hB i
  change (∫⁻ s, g s ∂exposurePairKernel S x a b δ q) =
    ∫⁻ ξ, (∫⁻ s, J ξ s) ∂exposureSamples S x a b q
  rw [exposurePairKernel_exact S x a b δ hx hd hg q hq.1 hq.2,
    fixed_tail_integral S hc hd hg hU hcap g hG gz,
    local_sample_integral S x a b q hq.1 hq.2 _ hJint hc]
  apply Finset.sum_congr rfl
  intro ij _
  congr 1
  have hEq (u : ℝ) : (∫⁻ s, J (((loadedPort S (x+q.1+q.2) hc).mass ij.1,
      (loadedPort S (x+q.1+q.2) hc).mass ij.2),u) s) =
    ∫⁻ s, highPairDensity U s (((loadedPort S (x+q.1+q.2) hc).mass ij.1,
      (loadedPort S (x+q.1+q.2) hc).mass ij.2),0)*g s := by
    rfl
  simp_rw [hEq,lintegral_const,parameter_probability.measure_univ,mul_one]

theorem actual_high_density_restrict (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    ((mixedExposureShearMeasure S x a b δ hx hd hg).mu.restrict (Ioi (8*U))) =
      volume.withDensity (highDensityENNReal U (actualSamples S x a b)) := by
  intro U
  ext A hA
  let g : ℝ → ℝ≥0∞ := (A ∩ Ioi (8*U)).indicator 1
  have hG : Measurable g := measurable_const.indicator (hA.inter measurableSet_Ioi)
  have gz (s : ℝ) (hs : s ≤ 8*U) : g s = 0 :=
    indicator_of_notMem (fun h : s ∈ A ∩ Ioi (8*U) => (not_lt_of_ge hs) h.2) _
  have he := mixed_tail_integral S x a b δ hx ha hb hd hg g hG gz
  change (∫⁻ s, g s ∂(mixedExposureShearMeasure S x a b δ hx hd hg).mu) =
      ∫⁻ s, highDensityENNReal U (actualSamples S x a b) s*g s at he
  rw [Measure.restrict_apply hA,← lintegral_indicator_one (hA.inter measurableSet_Ioi)]
  change (∫⁻ s, g s ∂(mixedExposureShearMeasure S x a b δ hx hd hg).mu) = _
  rw [he,withDensity_apply _ hA,← lintegral_indicator hA]
  apply lintegral_congr
  intro s
  by_cases hs : 8*U < s
  · by_cases hsa : s ∈ A <;> simp [g,hs,hsa]
  · by_cases hsa : s ∈ A <;> simp [g,hs,hsa,highDensityENNReal,highPairDensity]

theorem highWeight_bounds {U : ℝ} (hU : 0 < U) (μ : Measure ResolvedPair)
    [IsFiniteMeasure μ] (s : ℝ) :
    0 ≤ highWeight U μ s ∧ highWeight U μ s ≤ 4*μ.real univ := by
  unfold highWeight
  by_cases hs : 8*U < s
  · rw [ite_eq_left hs]
    have ht : Integrable (tailRatio U s) μ := by
      apply Integrable.of_bound (ratio_slice_measurable U s).aestronglyMeasurable 2
      exact ae_of_all μ (fun ξ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (tailRatio_bounds hU hs ξ).1]
        exact (tailRatio_bounds hU hs ξ).2)
    have hle := integral_mono_ae ht (integrable_const (2:ℝ))
      (ae_of_all μ (fun ξ => (tailRatio_bounds hU hs ξ).2))
    rw [integral_const,smul_eq_mul] at hle
    exact ⟨mul_nonneg (by norm_num) (integral_nonneg fun ξ => (tailRatio_bounds hU hs ξ).1),
      by linarith⟩
  · rw [ite_eq_right hs]
    exact ⟨le_rfl,mul_nonneg (by norm_num) ENNReal.toReal_nonneg⟩

theorem highWeight_tendsto {U : ℝ} (hU : 0 < U) (μ : Measure ResolvedPair)
    [IsFiniteMeasure μ] :
    Tendsto (highWeight U μ) atTop (𝓝 (2*μ.real univ)) := by
  have h : Tendsto (fun s => ∫ ξ, tailRatio U s ξ ∂μ) atTop (𝓝 (∫ _ : ResolvedPair, (1:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _ => 2)
    · exact Eventually.of_forall (fun s => (ratio_slice_measurable U s).aestronglyMeasurable)
    · filter_upwards [eventually_gt_atTop (8*U)] with s hs
      exact ae_of_all μ (fun ξ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (tailRatio_bounds hU hs ξ).1]
        exact (tailRatio_bounds hU hs ξ).2)
    · exact integrable_const 2
    · exact ae_of_all μ (fun ξ => tailRatio_limit U ξ)
  rw [integral_const,smul_eq_mul,mul_one] at h
  apply (h.const_mul 2).congr'
  filter_upwards [eventually_gt_atTop (8*U)] with s hs
  simp [highWeight,hs]

theorem highWeight_continuousAt {U s : ℝ} (hU : 0 < U) (hs : 8*U < s)
    (μ : Measure ResolvedPair) [IsFiniteMeasure μ] : ContinuousAt (highWeight U μ) s := by
  have ht : Tendsto (fun y => ∫ ξ, tailRatio U y ξ ∂μ) (𝓝 s)
      (𝓝 (∫ ξ, tailRatio U s ξ ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _ => 2)
    · exact Eventually.of_forall (fun y => (ratio_slice_measurable U y).aestronglyMeasurable)
    · filter_upwards [lt_mem_nhds hs] with y hy
      exact ae_of_all μ (fun ξ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (tailRatio_bounds hU hy ξ).1]
        exact (tailRatio_bounds hU hy ξ).2)
    · exact integrable_const 2
    · exact ae_of_all μ (fun ξ => (tailRatio_continuousAt hU hs ξ).tendsto)
  change Tendsto (highWeight U μ) (𝓝 s) (𝓝 (highWeight U μ s))
  rw [show highWeight U μ s = 2*∫ ξ, tailRatio U s ξ ∂μ by simp [highWeight,hs]]
  apply (ht.const_mul 2).congr'
  filter_upwards [lt_mem_nhds hs] with y hy
  simp [highWeight,hy]

/-- Actual high-energy clamped absorption coefficient. This is the
weighted clamped density, not the density of the released inverse. -/
def highClampedAbsorption (S : SpectralPort ι) (M x a b s : ℝ) : ℝ :=
  2*Real.pi*(M/(32*Real.pi^2))*
    highWeight (MixedKernelLog.ceilingMass S (x+a+b)) (actualSamples S x a b) s

theorem actual_weighted_clamped_absorption_limit (S : SpectralPort ι) (M x a b : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (highClampedAbsorption S M x a b) atTop (𝓝 (M*a*b/(8*Real.pi))) := by
  have hsum : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU : 0 < MixedKernelLog.ceilingMass S (x+a+b) := by
    unfold MixedKernelLog.ceilingMass
    linarith
  have h := (highWeight_tendsto hU (actualSamples S x a b)).const_mul (2*Real.pi*(M/(32*Real.pi^2)))
  rw [actualSamples_area S x a b ha hb] at h
  have he : 2*Real.pi*(M/(32*Real.pi^2))*(2*(a*b)) = M*a*b/(8*Real.pi) := by
    field_simp [Real.pi_ne_zero]
    ring
  rwa [he] at h

#print axioms actualSamples_area
#print axioms highWeight_eq_density
#print axioms mixed_tail_integral
#print axioms actual_high_density_restrict
#print axioms highWeight_bounds
#print axioms highWeight_tendsto
#print axioms highWeight_continuousAt
#print axioms actual_weighted_clamped_absorption_limit

section Imaginary

/-- Unsubtracted clamped off-axis response, using the literal same measure
as the Euclidean kernel. No released measure is used here. -/
def clampedComplex (P : PositiveShearMeasure) (M : ℝ) (ζ : ℂ) : ℂ :=
  ((M/(32*Real.pi^2):ℝ):ℂ) * ∫ y, ζ*((y:ℂ)/((y:ℂ)+ζ)) ∂P.mu

theorem actual_clampedComplex_euclidean (S : SpectralPort ι) (M x a b δ z : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hz : 0 ≤ z) :
    clampedComplex (mixedExposureShearMeasure S x a b δ hx hd hg) M (z:ℂ) =
      (pairKernelZ S.dynamics M x a b z : ℂ) := by
  rw [pairKernel_single_shear_measure S M x a b δ z hx hd hg hz]
  unfold clampedComplex PositiveShearMeasure.response
  simp only [integral_const_mul]
  push_cast
  rw [← integral_complex_ofReal]
  calc
    _ = (z:ℂ)*((M:ℂ)/(32*(Real.pi:ℂ)^2))*
      (∫ y : ℝ, (y:ℂ)/(y+z) ∂(mixedExposureShearMeasure S x a b δ hx hd hg).mu) := by ring
    _ = _ := by
      congr 1
      exact integral_congr_ae (ae_of_all _ (fun y => by push_cast; rfl))

private theorem lip_denom_add (s ε y : ℝ) :
    (y:ℂ)+Boundary.denominator s ε 0 = Boundary.denominator s ε y := by
  unfold Boundary.denominator
  push_cast
  ring

private theorem lip_denom_nonzero {s ε y : ℝ} (he : 0 < ε) :
    Boundary.denominator s ε y ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [Boundary.denominator,Complex.mul_im,he.ne'] at hi

private theorem lip_resolvent_integrable (P : PositiveShearMeasure) (s ε : ℝ) (he : 0 < ε) :
    Integrable (fun y : ℝ => (Boundary.denominator s ε y)⁻¹) P.mu := by
  have hfin := P.finite
  apply Integrable.of_bound (by
    exact (show Measurable (fun y : ℝ => (Boundary.denominator s ε y)⁻¹) by
      unfold Boundary.denominator; fun_prop).aestronglyMeasurable) ε⁻¹
  apply ae_of_all
  intro y
  rw [norm_inv]
  apply inv_anti₀ he
  have hi := Complex.abs_im_le_norm (Boundary.denominator s ε y)
  simpa [Boundary.denominator,Complex.mul_im,abs_of_pos he] using hi

private theorem lip_input_integrable (P : PositiveShearMeasure) (s ε : ℝ) (he : 0 < ε) :
    let ζ := Boundary.denominator s ε 0
    Integrable (fun y : ℝ => ζ*((y:ℂ)/((y:ℂ)+ζ))) P.mu := by
  intro ζ
  have hfin := P.finite
  apply ((integrable_const ζ).sub ((lip_resolvent_integrable P s ε he).const_mul (ζ^2))).congr
  apply ae_of_all
  intro y
  have hEq : (y:ℂ)+ζ = Boundary.denominator s ε y := lip_denom_add s ε y
  have hn : (y:ℂ)+ζ ≠ 0 := by rw [hEq]; exact lip_denom_nonzero he
  change ζ-ζ^2*(Boundary.denominator s ε y)⁻¹ = ζ*((y:ℂ)/((y:ℂ)+ζ))
  rw [← hEq]
  field_simp [hn]
  ring

private theorem lip_input_im (s ε y : ℝ) (he : 0 < ε) :
    let ζ := Boundary.denominator s ε 0
    (ζ*((y:ℂ)/((y:ℂ)+ζ))).im = -(y^2*Boundary.poisson s ε y) := by
  intro ζ
  have hEq : (y:ℂ)+ζ = Boundary.denominator s ε y := lip_denom_add s ε y
  have h : ζ*((y:ℂ)/((y:ℂ)+ζ)) =
      (y:ℂ)-((y^2:ℝ):ℂ)*(Boundary.denominator s ε y)⁻¹ := by
    rw [← hEq]
    push_cast
    field_simp [hEq,lip_denom_nonzero he]
    ring
  rw [h]
  simp [Boundary.denominator,Boundary.poisson,Complex.mul_im,Complex.mul_re,Complex.inv_im,
    Complex.normSq_apply,pow_two,div_eq_mul_inv,mul_assoc]

theorem clamped_lip_im_exact (P : PositiveShearMeasure) (M s ε : ℝ) (he : 0 < ε) :
    -2*(clampedComplex P M (Boundary.denominator s ε 0)).im =
      2*(M/(32*Real.pi^2))*(∫ y : ℝ, y^2*Boundary.poisson s ε y ∂P.mu) := by
  let ζ := Boundary.denominator s ε 0
  have hI := lip_input_integrable P s ε he
  have hi := Complex.imCLM.integral_comp_comm hI
  change (∫ y : ℝ, (ζ*((y:ℂ)/((y:ℂ)+ζ))).im ∂P.mu) = _ at hi
  have him (y : ℝ) : (ζ*((y:ℂ)/((y:ℂ)+ζ))).im =
      -(y^2*Boundary.poisson s ε y) := lip_input_im s ε y he
  simp_rw [him,integral_neg] at hi
  change -(∫ y : ℝ, y^2*Boundary.poisson s ε y ∂P.mu) =
    (∫ y : ℝ, ζ*((y:ℂ)/((y:ℂ)+ζ)) ∂P.mu).im at hi
  unfold clampedComplex
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  change -2*((M/(32*Real.pi^2))*(∫ y : ℝ, ζ*((y:ℂ)/((y:ℂ)+ζ)) ∂P.mu).im) = _
  rw [← hi]
  ring

private theorem clamped_poisson_integrable (P : PositiveShearMeasure) (s ε : ℝ) (he : 0 < ε) :
    Integrable (fun y : ℝ => y^2*Boundary.poisson s ε y) P.mu := by
  have hi := (Complex.imCLM.integrable_comp (lip_input_integrable P s ε he)).neg
  exact hi.congr (ae_of_all _ (fun y => by
    change -((Boundary.denominator s ε 0)*((y:ℂ)/((y:ℂ)+Boundary.denominator s ε 0))).im = _
    rw [lip_input_im s ε y he,neg_neg]))

private theorem low_tail_poisson_zero (P : PositiveShearMeasure) {T s : ℝ}
    (_hT : 0 ≤ T) (hs : T < s) :
    Tendsto (fun ε : ℝ => ∫ y in Iic T, y^2*Boundary.poisson s ε y ∂P.mu)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hfin := P.finite
  let μ := P.mu.restrict (Iic T)
  have hy : ∀ᵐ y ∂μ, 0 ≤ y ∧ y ≤ T := by
    filter_upwards [ae_mono (Measure.restrict_le_self) P.gap,
      ae_restrict_mem (μ:=P.mu) (measurableSet_Iic : MeasurableSet (Iic T))] with y hg hle
    exact ⟨P.gap_pos.le.trans hg,hle⟩
  have hlim : Tendsto (fun ε : ℝ => ∫ y : ℝ, y^2*Boundary.poisson s ε y ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _ => T^2/(s-T)^2)
    · exact Eventually.of_forall (fun ε => (show Measurable (fun y : ℝ => y^2*Boundary.poisson s ε y) by
        unfold Boundary.poisson; fun_prop).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
        nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with ε he he₁
      have he₀ : 0 < ε := he
      filter_upwards [hy] with y hy'
      have hden : 0 < (y-s)^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos he₀)
      have hbig : (s-T)^2 ≤ (y-s)^2+ε^2 := by
        rw [← neg_sq (y-s),neg_sub]
        nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hs.le)
          (sub_le_sub_left hy'.2 s) 2, sq_nonneg ε]
      have hnum : y^2*ε ≤ T^2 := by
        calc
          _ ≤ y^2*1 := mul_le_mul_of_nonneg_left (show ε ≤ 1 from he₁.le) (sq_nonneg y)
          _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ hy'.1 hy'.2 2
      have h0 : 0 ≤ y^2*Boundary.poisson s ε y :=
        mul_nonneg (sq_nonneg y) (div_nonneg he₀.le hden.le)
      rw [Real.norm_eq_abs,abs_of_nonneg h0,Boundary.poisson,← mul_div_assoc]
      exact (div_le_div_of_nonneg_right hnum hden.le).trans
        (div_le_div_of_nonneg_left (sq_nonneg T) (sq_pos_of_pos (sub_pos.mpr hs)) hbig)
    · exact integrable_const _
    · filter_upwards [hy] with y hy'
      have hn : (y-s)^2 ≠ 0 := (sq_pos_of_ne_zero (by linarith [hy'.2])).ne'
      have hn₀ : (y-s)^2+(0:ℝ)^2 ≠ 0 := by rw [zero_pow (by decide),add_zero]; exact hn
      have hd : ContinuousAt (fun ε : ℝ => (y-s)^2+ε^2) 0 := by fun_prop
      have hdiv : ContinuousAt (fun ε : ℝ => ε/((y-s)^2+ε^2)) 0 :=
        continuousAt_id.div hd hn₀
      have hC : ContinuousAt (fun ε : ℝ => y^2*(ε/((y-s)^2+ε^2))) 0 :=
        continuousAt_const.mul hdiv
      have ht := hC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
      simpa [Boundary.poisson] using ht
  simpa [μ] using hlim

theorem actual_clamped_imaginary_limit (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hs : 8*MixedKernelLog.ceilingMass S (x+a+b) < s) :
    Tendsto (fun ε : ℝ => -2*(clampedComplex (mixedExposureShearMeasure S x a b δ hx hd hg) M
      (Boundary.denominator s ε 0)).im) (𝓝[>] (0:ℝ)) (𝓝 (highClampedAbsorption S M x a b s)) := by
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  let U := MixedKernelLog.ceilingMass S (x+a+b)
  let μ := actualSamples S x a b
  let T := 8*U
  let f := highWeight U μ
  have hsum : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU : 0 < U := by unfold U MixedKernelLog.ceilingMass; linarith
  have hT : 0 ≤ T := by unfold T; positivity
  have hr : P.mu.restrict (Ioi T) =
      volume.withDensity (fun y => ENNReal.ofReal (f y/y^2)) := by
    have H := actual_high_density_restrict S x a b δ hx ha hb hd hg
    change P.mu.restrict (Ioi T) = volume.withDensity (highDensityENNReal U μ) at H
    rw [show highDensityENNReal U μ = (fun y => ENNReal.ofReal (f y/y^2)) from
      funext (highWeight_eq_density hU μ)] at H
    exact H
  have heq (ε : ℝ) : (∫ y in Ioi T, y^2*Boundary.poisson s ε y ∂P.mu) =
       ∫ y, f y*Boundary.poisson s ε y := by
    have hm : Measurable (fun y : ℝ => ENNReal.ofReal (f y/y^2)) :=
      ENNReal.measurable_ofReal.comp ((highWeight_measurable U μ).div
        (show Measurable (fun y : ℝ => y^2) by fun_prop))
    rw [hr,integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    change (ENNReal.ofReal (f y/y^2)).toReal • (y^2*Boundary.poisson s ε y) =
      f y*Boundary.poisson s ε y
    have hFy : 0 ≤ f y := (highWeight_bounds hU μ y).1
    rw [ENNReal.toReal_ofReal (div_nonneg hFy (sq_nonneg y)),smul_eq_mul]
    by_cases hy : T < y
    · have hy₀ := (hT.trans_lt hy).ne'
      field_simp [hy₀]
    · have hfy : f y = 0 := ite_eq_right hy
      simp [hfy]
  have hb (y : ℝ) : |f y| ≤ 4*μ.real univ := by
    rw [abs_of_nonneg (highWeight_bounds hU μ y).1]
    exact (highWeight_bounds hU μ y).2
  have hP := Boundary.poisson_tendsto f s (4*μ.real univ) hb
    (highWeight_measurable U μ) (highWeight_continuousAt hU hs μ)
  have hLo := low_tail_poisson_zero P hT hs
  have h := (hP.add hLo).const_mul (2*(M/(32*Real.pi^2)))
  simp only [add_zero] at h
  have hcoeff : 2*(M/(32*Real.pi^2))*(Real.pi*f s) = highClampedAbsorption S M x a b s := by
    unfold highClampedAbsorption f U μ
    ring
  rw [hcoeff] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε he
  have he₀ : 0 < ε := he
  rw [clamped_lip_im_exact P M s ε he₀,← heq ε]
  congr 1
  have hf := integral_add_compl (s:=Ioi T) measurableSet_Ioi (clamped_poisson_integrable P s ε he₀)
  simpa only [compl_Ioi] using hf

#print axioms actual_clampedComplex_euclidean
#print axioms clamped_lip_im_exact
#print axioms actual_clamped_imaginary_limit

end Imaginary

end
end SAQG.Release.MeasuredTimelike
