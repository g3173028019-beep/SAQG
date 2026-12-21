import Dynamics.MixedPairMeasure
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! The measured first-moment component of Release.MixedInverse, split
only to avoid importing the much larger released-inversion algebra when
constructing the §15.3 closed form. Same measured kernel and proof. -/
namespace SAQG.Full.Dynamics.MeasuredFirstShearMoment
open MeasureTheory ProbabilityTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open scoped Topology ENNReal BigOperators
noncomputable section

private theorem parameter_inv_diverges :
    (∫⁻ u : ℝ, ENNReal.ofReal (u⁻¹) ∂parameterMeasure) = ∞ := by
  by_contra h
  have hn : ∀ᵐ u : ℝ ∂parameterMeasure, 0 ≤ u⁻¹ :=
    parameter_ae.mono (fun _ hu => inv_nonneg.mpr hu.1.le)
  have hi : Integrable (fun u : ℝ => u⁻¹) parameterMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable measurable_inv.aestronglyMeasurable hn).1 h
  have hsub : (volume : Measure ℝ).restrict (Ioo 0 1) ≤ parameterMeasure :=
    Measure.restrict_mono Ioo_subset_Ioc_self le_rfl
  have hw : IntegrableOn (fun u : ℝ => u ^ (-1:ℝ)) (Ioo 0 1) := by
    simpa only [IntegrableOn,Real.rpow_neg_one] using hi.mono_measure hsub
  exact (lt_irrefl (-1:ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hw)

theorem parameter_fraction_inv_diverges :
    (∫⁻ u : ℝ, ENNReal.ofReal ((parameterFraction u)⁻¹) ∂parameterMeasure) = ∞ := by
  apply top_unique
  rw [← parameter_inv_diverges]
  apply lintegral_mono_ae
  filter_upwards [parameter_ae] with u hu
  have hp : 0 < parameterFraction u := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hle : parameterFraction u ≤ u := by
    unfold parameterFraction
    nlinarith [sq_nonneg u]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ hp hle)

/-- The parameter mass in a positive matched spectral summand cancels
exactly, before limiting or using any specific bound on the moving masses. -/
theorem single_pair_first_moment (m n W : ℝ) (hm : 0 < m) (hn : 0 < n) (hW : 0 ≤ W) :
    (∫⁻ s : ℝ, ENNReal.ofReal s ∂pairSpectrumMeasure m n W) =
      ENNReal.ofReal W *
        ∫⁻ u : ℝ, ENNReal.ofReal ((parameterFraction u)⁻¹) ∂parameterMeasure := by
  have hp : Measurable (fun u : ℝ => ENNReal.ofReal (pairPole m n u)) :=
    ENNReal.measurable_ofReal.comp (pair_pole_measurable m n)
  unfold pairSpectrumMeasure pairParameterMass
  rw [lintegral_map ENNReal.measurable_ofReal (pair_pole_measurable m n),
    lintegral_withDensity_eq_lintegral_mul _ (pair_density_measurable m n W) hp,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [parameter_ae] with u hu
  have hδ : 0 < min (m^2) (n^2) := lt_min (by positivity) (by positivity)
  have hL : 0 < pairParameter m n u := hδ.trans_le
    (pairParameter_floor m n _ u (min_le_left _ _) (min_le_right _ _) ⟨hu.1.le,hu.2.le⟩)
  have hD : 0 < parameterFraction u := mul_pos hu.1 (sub_pos.mpr hu.2)
  simp only [Pi.mul_apply, pairWeightDensity,pairPole,← ENNReal.ofReal_mul (div_nonneg hW hL.le),
    ← ENNReal.ofReal_mul hW]
  congr 1
  field_simp [hL.ne',hD.ne']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 900000 in
theorem fixed_loaded_first_moment_top (S : SpectralPort ι) (c δ : ℝ)
    (hc : 0 ≤ c) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    (∫⁻ s : ℝ, ENNReal.ofReal s ∂(loadedFixedMeasure S c δ hc hd hg).mu) = ∞ := by
  let P := loadedPort S c hc
  obtain ⟨i,hi⟩ : ∃ i, 0 < P.p i := by
    by_contra! h
    have ht : ∑ i, P.p i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    rw [P.p_unit] at ht
    norm_num at ht
  have hW : 0 < loadedPairWeight S c hc i i := mul_pos hi hi
  have hf : (∫⁻ s : ℝ, ENNReal.ofReal s ∂(loadedSingleMeasure S c hc i i).mu) = ∞ := by
    change (∫⁻ s : ℝ, ENNReal.ofReal s ∂pairSpectrumMeasure
      (loadedPairMass S c hc i) (loadedPairMass S c hc i) (loadedPairWeight S c hc i i)) = ∞
    rw [single_pair_first_moment _ _ _ (loadedPairMass_pos S c hc i)
      (loadedPairMass_pos S c hc i) hW.le,parameter_fraction_inv_diverges,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hW).ne']
  change (∫⁻ s : ℝ, ENNReal.ofReal s ∂(∑ ij : ι×ι, (loadedSingleMeasure S c hc ij.1 ij.2).mu)) = ∞
  rw [lintegral_finsetSum_measure]
  let f (ij : ι×ι) : ℝ≥0∞ := ∫⁻ s : ℝ, ENNReal.ofReal s ∂(loadedSingleMeasure S c hc ij.1 ij.2).mu
  have ht : f (i,i) = ∞ := hf
  have hle : f (i,i) ≤ ∑ ij, f ij :=
    Finset.single_le_sum (f := f) (fun _ _ => bot_le) (Finset.mem_univ (i,i))
  change (∑ ij, f ij) = ∞
  exact top_unique (ht ▸ hle)

private theorem exposure_mass_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < exposureMeasure a b univ := by
  unfold exposureMeasure
  rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
    Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero]
  exact ENNReal.mul_pos_iff.2 ⟨ENNReal.ofReal_pos.2 ha,ENNReal.ofReal_pos.2 hb⟩

/-- The first moment of the actual composed exposure kernel is infinite
provided both exposed load intervals have strictly positive length. -/
theorem mixed_loaded_first_moment_top (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    (∫⁻ s : ℝ, ENNReal.ofReal s ∂(mixedExposureShearMeasure S x a b δ hx hd hg).mu) = ∞ := by
  let μ := exposureMeasure a b
  let κ := exposurePairKernel S x a b δ
  change (∫⁻ s : ℝ, ENNReal.ofReal s ∂(μ.bind κ)) = ∞
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) ENNReal.measurable_ofReal.aemeasurable]
  have he : (fun q : ℝ×ℝ => ∫⁻ s : ℝ, ENNReal.ofReal s ∂κ q) =ᵐ[μ] fun _ => ∞ := by
    filter_upwards [exposure_support_inner a b] with q hq
    dsimp [κ]
    rw [exposurePairKernel_exact S x a b δ hx hd hg q hq.1 hq.2]
    exact fixed_loaded_first_moment_top S _ δ _ hd hg
  rw [lintegral_congr_ae he,lintegral_const]
  exact ENNReal.top_mul (exposure_mass_pos ha hb).ne'


theorem mixed_loaded_first_moment_not_integrable (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ) (hg : ∀ i,δ≤S.mass i^2) :
    ¬ Integrable (fun s : ℝ => s) (mixedExposureShearMeasure S x a b δ hx hd hg).mu := by
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  intro H
  have N : ∀ᵐ s ∂P.mu, 0≤s := P.gap.mono (fun _ a => P.gap_pos.le.trans a)
  have J := (lintegral_ofReal_ne_top_iff_integrable measurable_id.aestronglyMeasurable N).2 H
  exact J (mixed_loaded_first_moment_top S x a b δ hx ha hb hd hg)

#print axioms mixed_loaded_first_moment_not_integrable
end
end SAQG.Full.Dynamics.MeasuredFirstShearMoment
