import Release.ActualInverseMoments

/-! The literal released measure ν = F⋅N has a normalized first inverse
moment exactly τ∫ dν/t = 1 in the physical centre spectral pencil. -/
namespace SAQG.Release.ActualRecordInverseCalibration
open MeasureTheory Filter Set SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ActualInverseMoments
open SAQG.Release.InverseMoments
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

theorem gapped_probability_inverse_pos (P : Measure ℝ) [IsProbabilityMeasure P]
    (a : ℝ) (ha : 0<a) (hP : ∀ᵐ t ∂P, a≤t) :
    0 < moment P 0 0 := by
  have hInt : Integrable (fun t : ℝ => t⁻¹) P := by
    refine (integrable_const (a⁻¹ : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hP] with t ht
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ha.trans_le ht))]
    exact inv_anti₀ ha ht
  have hnon : (0 : ℝ→ℝ) ≤ᵐ[P] (fun t : ℝ => t⁻¹) :=
    hP.mono (fun t ht => inv_nonneg.mpr (ha.le.trans ht))
  have hs : Function.support (fun t : ℝ => t⁻¹) =ᵐ[P] (univ : Set ℝ) := by
    filter_upwards [hP] with t ht
    simp [Function.mem_support, (ha.trans_le ht).ne']
  unfold moment
  simp only [kernel,pow_zero,one_mul,add_zero]
  exact (integral_pos_iff_support_of_nonneg_ae hnon hInt).2 (by rw [measure_congr hs]; simp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_record_inverse_calibrated (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (N : Measure ℝ) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let τ := 1/moment P 0 0
    let ν := ENNReal.ofReal F • N
    RetardedPresentation Q M F N →
      (τ:ℂ) * (∫ t : ℝ, (t:ℂ)⁻¹ ∂ν) = 1 := by
  intro Q F P τ ν hRet
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ
    hM hx ha hb hδ hg).1
  have hQ : Q.mu univ ≠ 0 := by
    intro h0
    unfold F MixedInverse.physicalInertia at hF
    simp [Measure.real_def,h0] at hF
  haveI : IsProbabilityMeasure P := normalized_actual_clamped_probability Q hQ
  have hP : ∀ᵐ t ∂P, Q.minGap ≤ t := Measure.ae_smul_measure Q.gap _
  have hI := gapped_probability_inverse_pos P Q.minGap Q.gap_pos hP
  have hN := (inverse_moments_of_every_actual_retarded_presentation S M x a b δ
    hM hx ha hb hδ hg N hRet).2.1
  have M₀ : (∫ t : ℝ, t⁻¹ ∂N) = moment P 0 0 / F := by
    simpa only [moment,kernel,pow_zero,one_mul,add_zero] using hN
  simp only [←Complex.ofReal_inv,integral_complex_ofReal]
  rw [show (∫ t : ℝ, t⁻¹ ∂ν) = moment P 0 0 by
    unfold ν
    rw [integral_smul_measure, ENNReal.toReal_ofReal hF.le,smul_eq_mul,M₀]
    field_simp [hF.ne']]
  norm_cast
  exact one_div_mul_cancel hI.ne'

#print axioms gapped_probability_inverse_pos
#print axioms actual_record_inverse_calibrated
end
end SAQG.Release.ActualRecordInverseCalibration
