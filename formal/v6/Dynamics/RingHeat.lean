import Dynamics.MixedPairMeasure

/-! The positive heat weight occurring inside the printed mixed-load
representation in len:pressure, from the actual two measured mass
levels and their interpolated squared mass. Not a free single mass
or a fitted heat trace. The matrix Duhamel/trace identity is separate. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum
open scoped ENNReal Topology MeasureTheory
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem massSquaredMix_measurable : Measurable massSquaredMix := by
  unfold massSquaredMix mix
  fun_prop

def axialGapKernel (S : SpectralPort ι) (B : ℝ) : Kernel (LoadRange B) ℝ :=
  (pairSamplingKernel S B).map massSquaredMix

instance axialGapKernel_markov (S : SpectralPort ι) (B : ℝ) :
    IsMarkovKernel (axialGapKernel S B) := by
  refine ⟨fun c => ⟨?_⟩⟩
  rw [axialGapKernel, Kernel.map_apply _ massSquaredMix_measurable,
    Measure.map_apply massSquaredMix_measurable MeasurableSet.univ, preimage_univ]
  exact measure_univ

theorem loadedLevelLaw_gap (S : SpectralPort ι) (B δ : ℝ) (c : LoadRange B)
    (hg : ∀ i, δ ≤ S.mass i^2) : ∀ᵐ v ∂loadedLevelLaw S B c, δ ≤ v := by
  unfold loadedLevelLaw
  rw [ae_finsetSum_measure_iff]
  intro i _
  have H : ∀ᵐ v ∂Measure.dirac ((loadedPort S c.val c.property.1).mass i), δ ≤ v :=
    (ae_dirac_iff (measurableSet_Ici : MeasurableSet (Ici δ))).2 (loaded_gap S c.val δ c.property.1 hg i)
  exact ((Measure.AbsolutelyContinuous.rfl : Measure.dirac _ ≪ Measure.dirac _).smul_left _).ae_le H

theorem axialGapKernel_gap (S : SpectralPort ι) (B δ : ℝ) (c : LoadRange B)
    (hg : ∀ i, δ ≤ S.mass i^2) : ∀ᵐ v ∂axialGapKernel S B c, δ ≤ v := by
  have hi : ∀ᵐ u ∂parameterMeasure, u ∈ Ioo (0:ℝ) 1 := parameter_ae
  have hprob := parameter_probability
  let K := loadedLevelKernel S B
  have hK := loadedLevelLaw_gap S B δ c hg
  unfold axialGapKernel pairSamplingKernel
  rw [Kernel.map_apply _ massSquaredMix_measurable,
    ae_map_iff massSquaredMix_measurable.aemeasurable (measurableSet_Ici : MeasurableSet (Ici δ)),
    Kernel.prod_apply,Kernel.prod_apply,Kernel.const_apply]
  have hpair : ∀ᵐ ij ∂(K c).prod (K c), δ ≤ ij.1 ∧ δ ≤ ij.2 := by
    refine (Measure.ae_prod_iff_ae_ae ((measurableSet_Ici : MeasurableSet (Ici δ)).prod measurableSet_Ici)).2 ?_
    filter_upwards [hK] with i hi
    filter_upwards [hK] with j hj
    exact ⟨hi,hj⟩
  refine (Measure.ae_prod_iff_ae_ae (massSquaredMix_measurable measurableSet_Ici)).2 ?_
  filter_upwards [hpair] with ij hij
  filter_upwards [hi] with u hu
  have H1 := mul_nonneg (show 0 ≤ 1-u by linarith [hu.2]) (sub_nonneg.2 hij.1)
  have H2 := mul_nonneg hu.1.le (sub_nonneg.2 hij.2)
  change δ ≤ (1-u)*ij.1+u*ij.2
  nlinarith

def axialExposureGapKernel (S : SpectralPort ι) (x a b : ℝ) : Kernel (ℝ×ℝ) ℝ :=
  (axialGapKernel S (max 0 (x+a+b))).comap
    (clippedLoad x (max 0 (x+a+b)) (le_max_left _ _))
    (clippedLoad_measurable x (max 0 (x+a+b)) (le_max_left _ _))

instance axialExposureGapKernel_markov (S : SpectralPort ι) (x a b : ℝ) :
    IsMarkovKernel (axialExposureGapKernel S x a b) := by unfold axialExposureGapKernel; infer_instance

def axialGapMeasure (S : SpectralPort ι) (x a b : ℝ) : Measure ℝ :=
  axialExposureGapKernel S x a b ∘ₘ exposureMeasure a b

instance axialGapMeasure_finite (S : SpectralPort ι) (x a b : ℝ) :
    IsFiniteMeasure (axialGapMeasure S x a b) := by
  have : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  unfold axialGapMeasure
  infer_instance

theorem axialGapMeasure_gap (S : SpectralPort ι) (x a b δ : ℝ)
    (hg : ∀ i, δ ≤ S.mass i^2) : ∀ᵐ v ∂axialGapMeasure S x a b, δ ≤ v := by
  unfold axialGapMeasure
  rw [Measure.ae_comp_iff (measurableSet_Ici : MeasurableSet (Ici δ))]
  filter_upwards with q
  unfold axialExposureGapKernel
  rw [Kernel.comap_apply]
  exact axialGapKernel_gap _ _ _ _ hg

theorem axialGapMeasure_mass (S : SpectralPort ι) (x a b : ℝ) :
    axialGapMeasure S x a b univ = ENNReal.ofReal a * ENNReal.ofReal b := by
  change ((exposureMeasure a b).bind (axialExposureGapKernel S x a b)) univ = _
  rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
  simp only [measure_univ,lintegral_const,one_mul]
  unfold exposureMeasure
  rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
    Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero]

/-- W(t)/t² in the positive interpolated spectral representation. -/
def axialHeat (S : SpectralPort ι) (x a b t : ℝ) : ℝ :=
  ∫ y, Real.exp (-t*y) ∂axialGapMeasure S x a b

theorem axialHeat_measurable (S : SpectralPort ι) (x a b : ℝ) :
    Measurable (axialHeat S x a b) := by
  unfold axialHeat
  have hm : StronglyMeasurable (fun q : ℝ×ℝ => Real.exp (-q.1*q.2)) := by fun_prop
  exact hm.integral_prod_right'.measurable

theorem axialHeat_integrable_atom (S : SpectralPort ι) (x a b δ t : ℝ)
    (ht : 0 ≤ t) (hg : ∀ i, δ ≤ S.mass i^2) :
    Integrable (fun y => Real.exp (-t*y)) (axialGapMeasure S x a b) := by
  apply (integrable_const (Real.exp (-t*δ))).mono'
  · fun_prop
  · filter_upwards [axialGapMeasure_gap S x a b δ hg] with y hy
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonpos_left hy (by linarith)

theorem axialHeat_bounds (S : SpectralPort ι) (x a b δ t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hg : ∀ i, δ ≤ S.mass i^2) :
    0 < axialHeat S x a b t ∧ axialHeat S x a b t ≤ (a*b)*Real.exp (-δ*t) := by
  have hi := axialHeat_integrable_atom S x a b δ t ht hg
  constructor
  · unfold axialHeat
    apply (integral_pos_iff_support_of_nonneg (fun y => (Real.exp_pos _).le) hi).2
    rw [show Function.support (fun y : ℝ => Real.exp (-t*y)) = univ by
      ext; simp [Function.mem_support,Real.exp_ne_zero],axialGapMeasure_mass]
    exact ENNReal.mul_pos_iff.2 ⟨ENNReal.ofReal_pos.2 ha,ENNReal.ofReal_pos.2 hb⟩
  · have H : axialHeat S x a b t ≤ ∫ _ : ℝ, Real.exp (-t*δ) ∂axialGapMeasure S x a b := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [axialGapMeasure_gap S x a b δ hg] with y hy
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hy (by linarith))
    rw [integral_const,Measure.real_def,axialGapMeasure_mass,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal hb.le,smul_eq_mul] at H
    simpa only [neg_mul,mul_comm t δ] using H

/-- Exact pointwise exponential interpolation formula, with the
same loaded eigenvalues and projection weights as the pair response. -/
theorem axialGapKernel_laplace (S : SpectralPort ι) (B : ℝ) (c : LoadRange B)
    (t : ℝ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-t*y)) ∂axialGapKernel S B c) =
      ∑ ij : ι×ι, ENNReal.ofReal (loadedPairWeight S c.val c.property.1 ij.1 ij.2) *
        (∫⁻ u, ENNReal.ofReal (Real.exp (-t*mix u
          ((loadedPort S c.val c.property.1).mass ij.1)
          ((loadedPort S c.val c.property.1).mass ij.2))) ∂parameterMeasure) := by
  have hF : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-t*y))) := by fun_prop
  rw [axialGapKernel, Kernel.map_apply _ massSquaredMix_measurable,lintegral_map hF massSquaredMix_measurable]
  exact lintegral_samplingKernel S B c _ (hF.comp massSquaredMix_measurable)

#print axioms axialGapKernel_laplace
#print axioms axialHeat_bounds
end SAQG.Full.Dynamics
