import Dynamics.MixedPairMeasure
import Release.MeasuredInversion
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic

/-! On the actual loaded matched pair measure, the ordinary first moment
diverges. The spectral pole L/[u(1-u)] cancels the L in its weight W/L.
Consequently the inverse of the physical Euclidean kernel has no
instantaneous compliance. No timelike density regularity is asserted. -/
namespace SAQG.Release.MixedInverse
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

/-- The spectral first moment, admitting infinity, is the monotone
supremum of actual bounded cutoffs. -/
theorem truncated_first_moment (μ : Measure ℝ) :
    (⨆ n : ℕ, ∫⁻ y : ℝ, ENNReal.ofReal (min (n:ℝ) y) ∂μ) =
      ∫⁻ y : ℝ, ENNReal.ofReal y ∂μ := by
  let f (n : ℕ) (y : ℝ) := ENNReal.ofReal (min (n:ℝ) y)
  have hm (n : ℕ) : Measurable (f n) := by unfold f; fun_prop
  have hmon : Monotone f := fun _ _ h y =>
    ENNReal.ofReal_le_ofReal (min_le_min (by exact_mod_cast h) le_rfl)
  change (⨆ n, ∫⁻ y, f n y ∂μ) = _
  rw [← lintegral_iSup hm hmon]
  congr 1
  funext y
  apply le_antisymm
  · exact iSup_le (fun n => ENNReal.ofReal_le_ofReal (min_le_right _ _))
  · obtain ⟨n,hn⟩ := exists_nat_gt y
    apply le_iSup_of_le n
    change ENNReal.ofReal y ≤ ENNReal.ofReal (min (n:ℝ) y)
    rw [min_eq_right hn.le]

private theorem truncation_le_double_kernel {z y t : ℝ}
    (hz : 0 ≤ z) (hy : 0 < y) (ht : t ≤ z) :
    min t y ≤ 2*z*(y/(y+z)) := by
  have hden : 0 < y+z := by linarith
  have hh : min z y ≤ 2*z*(y/(y+z)) := by
    rw [← mul_div_assoc,le_div_iff₀ hden]
    by_cases h : y ≤ z
    · rw [min_eq_right h]
      nlinarith [mul_nonneg hy.le (sub_nonneg.mpr h)]
    · have hh' : z ≤ y := le_of_not_ge h
      rw [min_eq_left hh']
      nlinarith [mul_nonneg hz (sub_nonneg.mpr hh')]
  exact (min_le_min ht le_rfl).trans hh

/-- MCT on bounded cutoffs yields divergence of the measured real response,
not just divergence of an unobserved parameter integral. -/
theorem weighted_response_atTop (P : PositiveShearMeasure)
    (hInf : (∫⁻ y : ℝ, ENNReal.ofReal y ∂P.mu) = ∞) :
    Tendsto (fun z => z*P.response z) atTop atTop := by
  have hSup := truncated_first_moment P.mu
  rw [hInf] at hSup
  refine tendsto_atTop_atTop.2 (fun B => ?_)
  have hB : ENNReal.ofReal (2*B) < ⨆ n : ℕ,
      ∫⁻ y : ℝ, ENNReal.ofReal (min (n:ℝ) y) ∂P.mu := by
    rw [hSup]
    exact ENNReal.ofReal_lt_top
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp hB
  refine ⟨(n:ℝ),fun z hz => ?_⟩
  have hz₀ : 0 ≤ z := (Nat.cast_nonneg n).trans hz
  have hi : Integrable (fun y : ℝ => 2*z*(y/(y+z))) P.mu :=
    (positive_shear_response_integrable P z hz₀).const_mul (2*z)
  have hp : ∀ᵐ y ∂P.mu, 0 ≤ 2*z*(y/(y+z)) := by
    filter_upwards [P.gap] with y hy
    have hn := P.gap_pos.trans_le hy
    positivity
  have hle : (∫⁻ y : ℝ, ENNReal.ofReal (min (n:ℝ) y) ∂P.mu) ≤
      ∫⁻ y : ℝ, ENNReal.ofReal (2*z*(y/(y+z))) ∂P.mu := by
    apply lintegral_mono_ae
    filter_upwards [P.gap] with y hy
    exact ENNReal.ofReal_le_ofReal (truncation_le_double_kernel hz₀
      (P.gap_pos.trans_le hy) hz)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,integral_const_mul] at hle
  change _ ≤ ENNReal.ofReal (2*z*P.response z) at hle
  by_contra! hbad
  apply (not_le_of_gt hn)
  exact hle.trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem physical_pair_kernel_atTop (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    Tendsto (pairKernelZ S.dynamics M x a b) atTop atTop := by
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  let C := M/(32*Real.pi^2)
  have hC : 0 < C := by unfold C; positivity
  have hK := weighted_response_atTop P (mixed_loaded_first_moment_top S x a b δ hx ha hb hd hg)
  apply (hK.const_mul_atTop hC).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
  rw [pairKernel_single_shear_measure S M x a b δ z hx hd hg hz]
  unfold C P
  ring

private theorem nonzero_of_first_moment (P : PositiveShearMeasure)
    (hInf : (∫⁻ y : ℝ, ENNReal.ofReal y ∂P.mu) = ∞) :
    P.mu univ ≠ 0 := by
  intro h
  rw [Measure.measure_univ_eq_zero] at h
  simp [h] at hInf

/-- The observed inertia is the actual mixed total response at zero
multiplied by the manuscript's pair-kernel normalization. -/
def physicalInertia (P : PositiveShearMeasure) (M : ℝ) : ℝ :=
  (M/(32*Real.pi^2))*P.mu.real univ

private def normalizedShear (P : PositiveShearMeasure) (h : P.mu univ ≠ 0) :
    PositiveShearMeasure where
  mu := (P.mu univ)⁻¹ • P.mu
  finite := by
    have hfin := P.finite
    refine ⟨?_⟩
    rw [smul_apply,smul_eq_mul, ENNReal.inv_mul_cancel h (measure_lt_top P.mu univ).ne]
    exact ENNReal.one_lt_top
  minGap := P.minGap
  gap_pos := P.gap_pos
  gap := Measure.ae_smul_measure P.gap _

private instance normalizedShear_probability (P : PositiveShearMeasure) (h : P.mu univ ≠ 0) :
    IsProbabilityMeasure (normalizedShear P h).mu := by
  have hfin := P.finite
  constructor
  change (((P.mu univ)⁻¹ • P.mu) univ) = 1
  rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_lt_top P.mu univ).ne]

private theorem normalizedShear_response (P : PositiveShearMeasure) (h : P.mu univ ≠ 0) (z : ℝ) :
    (normalizedShear P h).response z = (P.mu.real univ)⁻¹*P.response z := by
  change (∫ s : ℝ, s/(s+z) ∂((P.mu univ)⁻¹ • P.mu)) = _
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  rfl

/-- Actual loaded mixed pair release. No instantaneous term is postulated
or discarded; it is proved zero from the measured ordered pair weights. -/
theorem physical_mixed_pair_released (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := physicalInertia Q M
    let K := pairKernelZ S.dynamics M x a b
    0 < F ∧ Tendsto K atTop atTop ∧
      ∃ N : Measure ℝ, (∀ᵐ y ∂N, 4*δ ≤ y) ∧
        ∀ z > 0, Integrable (fun y : ℝ => (y+z)⁻¹) N ∧
          (K z)⁻¹ = (F*z)⁻¹ + ∫ y, (y+z)⁻¹ ∂N := by
  dsimp only
  let Q := mixedExposureShearMeasure S x a b δ hx hd hg
  let F := physicalInertia Q M
  let K := pairKernelZ S.dynamics M x a b
  have hInf := mixed_loaded_first_moment_top S x a b δ hx ha hb hd hg
  have hQ := nonzero_of_first_moment Q hInf
  let P := normalizedShear Q hQ
  have hfin := Q.finite
  have hpos : 0 < Q.mu.real univ :=
    ENNReal.toReal_pos hQ (measure_lt_top Q.mu univ).ne
  have hF : 0 < F := by unfold F physicalInertia; positivity
  have ht : Tendsto K atTop atTop := physical_pair_kernel_atTop S M x a b δ hM hx ha hb hd hg
  have hK (z : ℝ) (hz : 0 ≤ z) : F*z*P.response z = K z := by
    have hr : P.response z = (Q.mu.real univ)⁻¹*Q.response z :=
      normalizedShear_response Q hQ z
    rw [hr]
    unfold K
    rw [pairKernel_single_shear_measure S M x a b δ z hx hd hg hz]
    change physicalInertia Q M * z * ((Q.mu.real univ)⁻¹*Q.response z) =
      z*(M/(32*Real.pi^2))*Q.response z
    unfold physicalInertia
    calc
      _ = z*(M/(32*Real.pi^2))*(Q.mu.real univ*(Q.mu.real univ)⁻¹)*Q.response z := by ring
      _ = _ := by rw [mul_inv_cancel₀ hpos.ne',mul_one]
  have htp : Tendsto (fun z => F*z*P.response z) atTop atTop :=
    ht.congr' ((eventually_ge_atTop (0:ℝ)).mono fun z hz => (hK z hz).symm)
  obtain ⟨d,N,_,hgap,hEq,hd₀⟩ := MeasuredInversion.dynamics_shear_positive_inverse P F hF
  have hzero := hd₀ htp
  refine ⟨hF,ht,N,hgap,?_⟩
  intro z hz
  have h := hEq z hz
  change _ ∧ (F*z*P.response z)⁻¹ = d+(F*z)⁻¹+∫ y, (y+z)⁻¹ ∂N at h
  rw [hK z hz.le,hzero,zero_add] at h
  exact h

#print axioms parameter_fraction_inv_diverges
#print axioms single_pair_first_moment
#print axioms fixed_loaded_first_moment_top
#print axioms mixed_loaded_first_moment_top
#print axioms truncated_first_moment
#print axioms weighted_response_atTop
#print axioms physical_pair_kernel_atTop
#print axioms physical_mixed_pair_released

end
end SAQG.Release.MixedInverse
