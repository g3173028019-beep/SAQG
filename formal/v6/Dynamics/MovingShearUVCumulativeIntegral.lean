import Dynamics.MovingShearUVMeasuredDifference
import Dynamics.MovingShearUVPrimitive
import Dynamics.MovingShearUVCutoffSign
import Dynamics.MovingShearUVActualPair

/-! The actual cumulative signed probe equals the difference of the
source phase-space primitives integrated against their real measures. -/
namespace SAQG.Full.Dynamics.MovingShearUVCumulativeIntegral
open SAQG.Quantum MeasureTheory Set Filter
open SAQG.Release.MeasuredAllTimelike SAQG.Release.MeasuredTimelike
open MovingShearUVScalar MovingShearUVPrimitive MovingShearUVMeasuredDifference
open MovingShearUVCutoffSign MovingShearUVActualPair Section16PoleMeasure Section16PoleDensityMeasure
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 780000

private theorem positive_cutoff_fubini {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SFinite μ] (K : ℝ → α → ℝ≥0∞) (MK : Measurable (Function.uncurry K))
    (KF : ∀ s p, K s p≠∞) (R : ℝ)
    (MF : (∫⁻ s, ∫⁻ p, K s p ∂μ)≠∞) :
    (∫ s in Ioo (0:ℝ) R, s/2*(∫⁻ p, K s p ∂μ).toReal) =
      ∫ p, (∫ s in Ioo (0:ℝ) R, s/2*(K s p).toReal) ∂μ := by
  let τ := volume.restrict (Ioo (0:ℝ) R)
  let F := fun s : ℝ=>∫⁻ p, K s p ∂μ
  let G := fun q : ℝ×α => ENNReal.ofReal (q.1/2)*K q.1 q.2
  have MF' : Measurable F := MK.lintegral_prod_right'
  have MG : Measurable G := (ENNReal.measurable_ofReal.comp
    (measurable_fst.div_const 2)).mul MK
  have GE (s : ℝ) : (∫⁻ p, G (s,p) ∂μ) = ENNReal.ofReal (s/2)*F s := by
    change (∫⁻ p, ENNReal.ofReal (s/2)*K s p ∂μ)=ENNReal.ofReal (s/2)*(∫⁻ p,K s p ∂μ)
    have M : Measurable (K s) := MK.comp (measurable_const.prodMk measurable_id)
    exact lintegral_const_mul _ M
  have GT : (∫⁻ q, G q ∂τ.prod μ)≠∞ := by
    rw [lintegral_prod G MG.aemeasurable]
    simp_rw [GE]
    apply ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top MF
        (lintegral_mono' Measure.restrict_le_self le_rfl)) :
        ENNReal.ofReal (R/2)*(∫⁻ s, F s ∂τ)≠∞)
    rw [← lintegral_const_mul _ MF']
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hs.2.le (by norm_num))) (by positivity)
  have GI := integrable_toReal_of_lintegral_ne_top MG.aemeasurable GT
  have SW := integral_integral_swap (μ:=τ) (ν:=μ) (f:=fun s p => (G (s,p)).toReal) GI
  have E (s : ℝ) (hs : s∈Ioo (0:ℝ) R) :
      (∫ p, (G (s,p)).toReal ∂μ)=s/2*(F s).toReal := by
    have M : Measurable (fun p => G (s,p)) := MG.comp (measurable_const.prodMk measurable_id)
    rw [integral_toReal M.aemeasurable (ae_of_all _ (fun p =>
      lt_top_iff_ne_top.2 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (KF s p)))),
      GE,ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg hs.1.le (by norm_num))]
  have H (p : α) :
      (∫ s in Ioo (0:ℝ) R, (G (s,p)).toReal)=
        ∫ s in Ioo (0:ℝ) R, s/2*(K s p).toReal := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    change (ENNReal.ofReal (s/2)*K s p).toReal=s/2*(K s p).toReal
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg hs.1.le (by norm_num))]
  change (∫ s in Ioo (0:ℝ) R, ∫ p, (G (s,p)).toReal ∂μ)=
    ∫ p, (∫ s in Ioo (0:ℝ) R, (G (s,p)).toReal) ∂μ at SW
  simp_rw [H] at SW
  rwa [setIntegral_congr_fun measurableSet_Ioo E] at SW

private theorem pair_branch_measured_cutoff (m n R : ℝ) (hm : 0<m) (hn : 0<n) :
    (∫ s in Ioo (0:ℝ) R, s/2*(physicalPairDensity s ((m^2,n^2),0)).toReal)=
      pairNormalizedCutoff m n R := by
  rw [← original_pair_cutoff_primitive m n R hm hn]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change s/2*(physicalPairDensity s ((m^2,n^2),0)).toReal=measuredNormalizedPair m n s/s
  rw [same_normalized_pair_clamped_density m n s hm hn hs.1]
  field_simp [hs.1.ne']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_measured_pair_cutoff (S : SpectralPort ι) (x a b δ R : ℝ)
    (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    (∫ s in Ioo (0:ℝ) R, s/2*(actualClampedDensityENNReal S x a b s).toReal)=
      ∫ q, pairNormalizedCutoff (Real.sqrt q.1.1) (Real.sqrt q.1.2) R ∂actualSamples S x a b := by
  let ν := actualSamples S x a b
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  let _ : IsFiniteMeasure P.mu := P.finite
  have H : (∫⁻ s, ∫⁻ q, physicalPairDensity s q ∂ν)≠∞ := by
    have E := actual_mixed_measure_density S x a b δ hx hd hg
    have EU : P.mu univ=∫⁻ s, actualClampedDensityENNReal S x a b s := by
      rw [E,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change (∫⁻ s,actualClampedDensityENNReal S x a b s)≠∞
    rw [← EU]
    exact measure_ne_top P.mu _
  have K (s : ℝ) (q : ResolvedPair) : physicalPairDensity s q≠∞ := by
    unfold physicalPairDensity oneBranchPairDensity
    dsimp only
    split
    · exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  have F := positive_cutoff_fubini ν physicalPairDensity physicalPairDensity_measurable K R H
  change (∫ s in Ioo (0:ℝ) R, s/2*(∫⁻ q, physicalPairDensity s q ∂ν).toReal)=_
  rw [F]
  apply integral_congr_ae
  filter_upwards [original_pair_sampler_mass_square_box S x a b δ hg] with q hq
  have P1 := hd.trans_le hq.1.1
  have P2 := hd.trans_le hq.2.1
  let m := Real.sqrt q.1.1
  let n := Real.sqrt q.1.2
  have E (s : ℝ) : physicalPairDensity s q=physicalPairDensity s ((m^2,n^2),0) := by
    dsimp only [m,n]
    rw [Real.sq_sqrt P1.le,Real.sq_sqrt P2.le]
    rfl
  simp_rw [E]
  exact pair_branch_measured_cutoff m n R (Real.sqrt_pos.2 P1) (Real.sqrt_pos.2 P2)

omit [DecidableEq ι] in
theorem original_measured_compliance_cutoff (S : SpectralPort ι) (x a b δ R : ℝ)
    (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    let ν := originalComplianceGaps S x a b δ hd hg
    (∫ s in Ioo (0:ℝ) R, s/2*(mixedDensity ν s).toReal)=
      ∫ y, pairNormalizedCutoff (Real.sqrt y) (Real.sqrt y) R ∂ν := by
  intro ν
  let _ : IsFiniteMeasure ν := originalComplianceGaps_finite S x a b δ hd hg
  have A := original_compliance_gaps_delta S x a b δ hx hd hg
  let P := positivePoleMeasure ν δ hd A
  let _ : IsFiniteMeasure P.mu := P.finite
  have H : (∫⁻ s, ∫⁻ y, singleDensity y s ∂ν)≠∞ := by
    have E := pole_measure_is_mixed_density ν δ hd A
    have EU : P.mu univ=∫⁻ s, mixedDensity ν s := by
      change (poleMeasure ν δ) univ=_
      rw [E,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change (∫⁻ s,mixedDensity ν s)≠∞
    rw [← EU]
    exact measure_ne_top P.mu _
  have M : Measurable (fun p : ℝ×ℝ => singleDensity p.2 p.1) :=
    singleDensity_joint_measurable.comp (measurable_snd.prodMk measurable_fst)
  have K (s y : ℝ) : singleDensity y s≠∞ := by
    unfold singleDensity oneBranchPairDensity
    split
    · exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  have F := positive_cutoff_fubini ν (fun s y=>singleDensity y s) M K R H
  change (∫ s in Ioo (0:ℝ) R, s/2*(∫⁻ y, singleDensity y s ∂ν).toReal)=_
  rw [F]
  apply integral_congr_ae
  filter_upwards [A] with y hy
  have Y : 0<y := hd.trans_le hy
  let m := Real.sqrt y
  have E (s : ℝ) : singleDensity y s=physicalPairDensity s ((m^2,m^2),0) := by
    have W : (m+m)^2=4*y := by change (Real.sqrt y+Real.sqrt y)^2=4*y; nlinarith [Real.sq_sqrt Y.le]
    unfold singleDensity physicalPairDensity
    dsimp only
    rw [Real.sqrt_sq (Real.sqrt_nonneg y),W]
  simp_rw [E]
  exact pair_branch_measured_cutoff m m R (Real.sqrt_pos.2 Y) (Real.sqrt_pos.2 Y)

theorem original_signed_cumulative_is_same_spectra (S : SpectralPort ι)
    (x a b δ R : ℝ) (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    let ν := originalComplianceGaps S x a b δ hd hg
    cumulative (originalSignedShear S x a b δ hd hg) R =
      (∫ q, pairNormalizedCutoff (Real.sqrt q.1.1) (Real.sqrt q.1.2) R ∂actualSamples S x a b) -
      ∫ y, pairNormalizedCutoff (Real.sqrt y) (Real.sqrt y) R ∂ν := by
  intro ν
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  let D := actualClampedDensityENNReal S x a b
  let D' := mixedDensity ν
  let g := originalSignedShear S x a b δ hd hg
  let _ : IsFiniteMeasure P.mu := P.finite
  let _ : IsFiniteMeasure ν := originalComplianceGaps_finite S x a b δ hd hg
  let Q := positivePoleMeasure ν δ hd (original_compliance_gaps_delta S x a b δ hx hd hg)
  let _ : IsFiniteMeasure Q.mu := Q.finite
  have MD : Measurable D := actualClampedDensity_measurable S x a b
  have MD' : Measurable D' := singleDensity_joint_measurable.lintegral_prod_left'
  have Id := (density_mass_certificate P.mu D MD (actual_mixed_measure_density S x a b δ hx hd hg)).1
  have Id' := (density_mass_certificate Q.mu D' MD'
    (pole_measure_is_mixed_density ν δ hd (original_compliance_gaps_delta S x a b δ hx hd hg))).1
  have W (f : ℝ → ℝ≥0∞) (Mf : Measurable f) (If : Integrable fun s => (f s).toReal) :
      IntegrableOn (fun s : ℝ => s/2*(f s).toReal) (Ioo 0 R) := by
    refine (If.const_mul (R/2)).integrableOn.mono' ((measurable_id.div_const 2).mul
      Mf.ennreal_toReal).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hs.1.le (by norm_num)) ENNReal.toReal_nonneg)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hs.2.le (by norm_num)) ENNReal.toReal_nonneg
  have E : cumulative g R=∫ s in Ioo (0:ℝ) R, s*g s := by
    unfold cumulative
    rw [← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iic.nullMeasurableSet
      (fun _ h=>h.2) (ae_of_all _ fun s h=>?_ )
    have U : s≤0 := le_of_not_gt (fun hs=>h.2 ⟨hs,h.1⟩)
    rw [show g s=0 from original_signed_shear_zero_nonpositive S x a b δ s hx hd hg U,mul_zero]
  change cumulative g R=_
  rw [E]
  have Eq (s : ℝ) : s*g s=s/2*(D s).toReal-s/2*(D' s).toReal := by
    unfold g originalSignedShear D D' ν
    ring
  simp_rw [Eq]
  rw [integral_sub (W D MD Id) (W D' MD' Id')]
  rw [original_measured_pair_cutoff S x a b δ R hx hd hg,
    original_measured_compliance_cutoff S x a b δ R hx hd hg]

#print axioms original_measured_pair_cutoff
#print axioms original_measured_compliance_cutoff
#print axioms original_signed_cumulative_is_same_spectra
end
end SAQG.Full.Dynamics.MovingShearUVCumulativeIntegral
