import Dynamics.MovingShearUVCumulativeIntegral
import Dynamics.MovingShearUVEarlyQuiet
import Dynamics.MovingShearUVCutoffSignAE
import Dynamics.MovingShearNuDivergence
import Dynamics.MovingShearUVComplianceCorrected
import Dynamics.MovingShearUVPairCorrected
import Dynamics.MovingShearUVExposureMeans

/-! Actual §30 sign chain after the two literal rectangular exposure
moment equalities. No late pointwise sign or absolute first
signed spectral moment is assumed. -/
namespace SAQG.Full.Dynamics.MovingShearUVSignClosure
open SAQG.Quantum SAQG.Release.MeasuredTimelike MeasureTheory Filter Set
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LoadedSecular
open MovingShearUVMeasuredDifference MovingShearUVCumulativeIntegral
open MovingShearUVResidualAverage MovingShearUVResidual MovingShearUVPrimitive
open MovingShearUVCutoffSign MovingShearUVCutoffSignAE MovingShearUVEarlyQuiet
open MovingShearNuBase MovingShearNuDivergence MovingShearActualNuTail
open MovingShearUVComplianceCorrected MovingShearUVPairCorrected MovingShearNuFirstTail
open MovingShearComplianceTail MovingShearUVExposureMeans
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairSampleLog (q : ResolvedPair) : ℝ := Real.log (Real.sqrt q.1.1*Real.sqrt q.1.2)
def pairSampleMass (q : ResolvedPair) : ℝ := q.1.1+q.1.2

omit [DecidableEq ι] in
theorem original_compliance_gaps_area (S : SpectralPort ι) (x a b δ : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    (originalComplianceGaps S x a b δ hd hg).real univ=a*b := by
  let ν := actualNu S δ hd hg
  have N : ν univ=1 := guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)
  let _ : IsProbabilityMeasure ν := ⟨N⟩
  unfold originalComplianceGaps Measure.real
  change (((exposureMeasure a b).prod ν).map (exposureGap x) univ).toReal=a*b
  rw [Measure.map_apply (exposureGap_measurable x) MeasurableSet.univ,preimage_univ,
    ← univ_prod_univ,Measure.prod_prod,N,mul_one]
  exact original_exposure_real_area a b ha hb

theorem original_cumulative_eq_residual_difference
    (S : SpectralPort ι) (x a b δ R : ℝ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (hR : max 1 (8*pairResidualCap S x a b)≤R)
    (hLogP : Integrable pairSampleLog (actualSamples S x a b))
    (hLogC : Integrable Real.log (originalComplianceGaps S x a b δ hd hg))
    (hLog : (∫ q, pairSampleLog q ∂actualSamples S x a b)=
      ∫ y, Real.log y ∂originalComplianceGaps S x a b δ hd hg) :
    cumulative (originalSignedShear S x a b δ hd hg) R =
      (∫ q, pairLogResidual R q ∂actualSamples S x a b) -
        ∫ y, complianceLogResidual R y ∂originalComplianceGaps S x a b δ hd hg := by
  let μ := actualSamples S x a b
  let ν := originalComplianceGaps S x a b δ hd hg
  let _ : IsFiniteMeasure ν := originalComplianceGaps_finite S x a b δ hd hg
  have c1 : 1≤R := (le_max_left _ _).trans hR
  have IP := original_pair_log_residual_integrable S x a b δ R hd hg hR
  have IC := original_compliance_log_residual_integrable S x a b δ R hx hd hg c1
  have A1 : μ.real univ=a*b := actualSamples_area S x a b ha hb
  have A2 : ν.real univ=a*b := original_compliance_gaps_area S x a b δ ha hb hd hg
  have EP : (∫ q, pairNormalizedCutoff (Real.sqrt q.1.1) (Real.sqrt q.1.2) R ∂μ) =
      (∫ q, pairLogResidual R q ∂μ)+(a*b)*Real.log R-∫ q, pairSampleLog q ∂μ := by
    have J (q : ResolvedPair) :
        pairNormalizedCutoff (Real.sqrt q.1.1) (Real.sqrt q.1.2) R =
          pairLogResidual R q+Real.log R-pairSampleLog q := by
      unfold pairLogResidual pairResidual pairSampleLog
      ring
    simp_rw [J]
    have L : Integrable (fun q : ResolvedPair => pairLogResidual R q + Real.log R) μ :=
      IP.add (integrable_const _)
    rw [integral_sub L hLogP, integral_add IP (integrable_const _),integral_const,A1,smul_eq_mul]
  have EC : (∫ y, pairNormalizedCutoff (Real.sqrt y) (Real.sqrt y) R ∂ν) =
      (∫ y, complianceLogResidual R y ∂ν)+(a*b)*Real.log R-∫ y, Real.log y ∂ν := by
    have J : (fun y : ℝ => pairNormalizedCutoff (Real.sqrt y) (Real.sqrt y) R) =ᵐ[ν]
      fun y => complianceLogResidual R y+Real.log R-Real.log y := by
      filter_upwards [original_compliance_gaps_delta S x a b δ hx hd hg] with y hy
      have Y := hd.trans_le hy
      unfold complianceLogResidual pairResidual
      rw [← pow_two,Real.sq_sqrt Y.le]
      ring
    have L : Integrable (fun y : ℝ => complianceLogResidual R y + Real.log R) ν :=
      IC.add (integrable_const _)
    rw [integral_congr_ae J,integral_sub L hLogC,integral_add IC (integrable_const _),
      integral_const,A2,smul_eq_mul]
  rw [original_signed_cumulative_is_same_spectra S x a b δ R hx hd hg,EP,EC,hLog]
  ring

theorem original_cumulative_eq_corrected_difference
    (S : SpectralPort ι) (x a b δ R : ℝ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (hR : max 1 (8*pairResidualCap S x a b)≤R)
    (hLogP : Integrable pairSampleLog (actualSamples S x a b))
    (hLogC : Integrable Real.log (originalComplianceGaps S x a b δ hd hg))
    (hLog : (∫ q, pairSampleLog q ∂actualSamples S x a b)=
      ∫ y, Real.log y ∂originalComplianceGaps S x a b δ hd hg)
    (hFirst : (∫ q, pairSampleMass q ∂actualSamples S x a b)=
      2*(∫ y, y ∂originalComplianceGaps S x a b δ hd hg)) :
    cumulative (originalSignedShear S x a b δ hd hg) R =
      (∫ q, pairLogResidual R q+pairSampleMass q/R ∂actualSamples S x a b) -
        ∫ y, correctedCompliance R y ∂originalComplianceGaps S x a b δ hd hg := by
  have c1 : 1≤R := (le_max_left _ _).trans hR
  have IP := original_pair_log_residual_integrable S x a b δ R hd hg hR
  have IC := original_compliance_log_residual_integrable S x a b δ R hx hd hg c1
  have LP : Integrable pairSampleMass (actualSamples S x a b) :=
    original_pair_mass_sum_integrable S x a b δ hd hg
  have LC := original_compliance_gaps_first_absolute_moment S x a b δ hx hd hg
  rw [original_cumulative_eq_residual_difference S x a b δ R hx ha hb hd hg hR hLogP hLogC hLog]
  unfold correctedCompliance
  rw [integral_add IP (LP.div_const R),integral_add IC ((LC.const_mul 2).div_const R),
    integral_div,integral_div,integral_const_mul,hFirst]
  ring

theorem original_signed_cumulative_eventually_positive_of_exposure_means
    (S : SpectralPort ι) (x a b δ : ℝ) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (vis : ∃ i j, 0<S.w i ∧ 0<S.w j ∧ S.mass i^2≠S.mass j^2)
    (hLogP : Integrable pairSampleLog (actualSamples S x a b))
    (hLogC : Integrable Real.log (originalComplianceGaps S x a b δ hd hg))
    (hLog : (∫ q, pairSampleLog q ∂actualSamples S x a b)=
      ∫ y, Real.log y ∂originalComplianceGaps S x a b δ hd hg)
    (hFirst : (∫ q, pairSampleMass q ∂actualSamples S x a b)=
      2*(∫ y, y ∂originalComplianceGaps S x a b δ hd hg)) :
    ∀ᶠ R in atTop, 0<cumulative (originalSignedShear S x a b δ hd hg) R := by
  let ν := actualNu S δ hd hg
  let V := variance S
  let B := pairResidualCap S x a b
  let K := (8*B^2+144*V)/3+1
  obtain ⟨T₀,_,HM⟩ := original_compliance_true_nu_tail_envelope S δ hd hg vis
  obtain ⟨T₁,_,HF⟩ := original_nu_uniform_first_tail S δ hd hg vis
  obtain ⟨U,UP,HU⟩ := original_nu_truncated_second_moment_unbounded S δ hd hg vis K
  filter_upwards [eventually_ge_atTop (max 1 (8*B)),eventually_ge_atTop (8*T₀),
    eventually_ge_atTop (8*T₁),eventually_ge_atTop (8*U),
    eventually_gt_atTop (8*(x+a+b))] with R hR hT₀ hT₁ hU hC
  have c1 : 1≤R := (le_max_left _ _).trans hR
  have R0 : 0<R := zero_lt_one.trans_le c1
  have hM : ν.real (Ioi (R/8)) ≤ 2*V/(R/8)^2 := (HM _ (by linarith)).2
  have hF : (∫ y in Ioi (R/8), y ∂ν)≤4*V/(R/8) := HF _ (by linarith)
  have L := original_pair_corrected_residual_average_lower S x a b δ R ha.le hb.le hd hg hR
  have H := original_compliance_corrected_exposure_upper S x a b δ R hx ha.le hb.le hd hg
    c1 hC hM hF
  have Cut : K<∫ y in Iic (R/8), y^2 ∂ν := HU.trans_le
    (setIntegral_mono_set (original_nu_truncated_square_integrable S δ (R/8) hd hg)
      (ae_of_all _ fun y => sq_nonneg y)
      (Eventually.of_forall fun y hy => (show y≤U from hy).trans (show U≤R/8 by linarith)))
  have A0 : 0<3*(∫ y in Iic (R/8), y^2 ∂ν)-8*B^2-144*V := by unfold K at Cut; linarith
  have A1 : 0< ((3*(∫ y in Iic (R/8), y^2 ∂ν)-8*B^2-144*V)/R^2)*(a*b) :=
    mul_pos (div_pos A0 (sq_pos_of_pos R0)) (mul_pos ha hb)
  rw [original_cumulative_eq_corrected_difference S x a b δ R hx ha.le hb.le hd hg hR
    hLogP hLogC hLog hFirst]
  refine A1.trans_le ?_
  have F : ((3*(∫ y in Iic (R/8), y^2 ∂ν)-8*B^2-144*V)/R^2)*(a*b)=
      -(8*B^2/R^2)*(a*b) -
        ((-3*(∫ y in Iic (R/8),y^2 ∂ν)+144*V)/R^2)*(a*b) := by ring
  rw [F]
  exact sub_le_sub L H

variable [Nonempty ι]

theorem original_uv_three_sign_reversals_of_exposure_means
    (S : SpectralPort ι) (B : BaseFirstTwo S) (x a b δ : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (hv : ∀ i, 0<S.w i) (hDist : Function.Injective (baseGap S))
    (hLogP : Integrable pairSampleLog (actualSamples S x a b))
    (hLogC : Integrable Real.log (originalComplianceGaps S x a b δ hd hg))
    (hLog : (∫ q, pairSampleLog q ∂actualSamples S x a b)=
      ∫ y, Real.log y ∂originalComplianceGaps S x a b δ hd hg)
    (hFirst : (∫ q, pairSampleMass q ∂actualSamples S x a b)=
      2*(∫ y, y ∂originalComplianceGaps S x a b δ hd hg)) :
    let g := originalSignedShear S x a b δ hd hg
    ∃ p q r t : ℝ, 0<p ∧ p<q ∧ q<r ∧ r<t ∧ 0<g p ∧ g q<0 ∧ 0<g r ∧ g t<0 := by
  intro g
  let l := 4*lowest S x
  let r := 4*(guideF S.dynamics 0+x)
  have Edge : l<r := original_quiet_gap_edges S B x hx (hv B.second)
  have Vis : ∃ i j, 0<S.w i ∧ 0<S.w j ∧ S.mass i^2≠S.mass j^2 :=
    ⟨B.first,B.second,hv B.first,hv B.second,(B.strictly_first _ B.different.symm).ne⟩
  have hI := original_signed_shear_integrable_and_zero_static S x a b δ hx ha.le hb.le hd hg
  have Local (R : ℝ) : IntegrableOn (fun s=>s*g s) (Iic R) :=
    original_signed_shear_locally_weighted_integrable S x a b δ R hx ha.le hb.le hd hg
  have L : Tendsto (cumulative g) atTop (𝓝 0) := by
    apply (original_average_uv_log_residual_difference_tendsto S x a b δ hx hd hg).congr'
    filter_upwards [eventually_ge_atTop (max 1 (8*pairResidualCap S x a b))] with R hR
    exact (original_cumulative_eq_residual_difference S x a b δ R hx ha.le hb.le hd hg hR
      hLogP hLogC hLog).symm
  have Early (s : ℝ) (hs : s≤r) : 0≤g s :=
    original_signed_shear_nonneg_below_compliance_edge S x a b δ s hd hg hs
  have HOpen := original_uv_early_true_positive S x a b δ hx ha hb hd hg hv hDist
  have End := original_signed_cumulative_eventually_positive_of_exposure_means S x a b δ hx ha hb
    hd hg Vis hLogP hLogC hLog hFirst
  obtain ⟨p,q,u,t,hpq,hqu,hut,hp,hq,hu,ht⟩ :=
    true_ae_cutoff_moments_force_three_probe_sign_changes g l r Edge hI.1 Local hI.2 L Early HOpen End
  have P0 : 0<p := by
    by_contra! H
    have Z : g p=0 := original_signed_shear_zero_nonpositive S x a b δ p hx hd hg H
    exact hp.ne' Z
  exact ⟨p,q,u,t,P0,hpq,hqu,hut,hp,hq,hu,ht⟩

/-- Exact original §30 sign-reversal claim on the actual two-mass
and same-body compliance cuts. At least four positive-frequency probes
have alternating signs. All actual exposure moment identities are
consumed below, rather than introduced as premises. -/
theorem original_uv_three_sign_reversals
    (S : SpectralPort ι) (B : BaseFirstTwo S) (x a b δ : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (hv : ∀ i, 0<S.w i) (hDist : Function.Injective (baseGap S)) :
    let g := originalSignedShear S x a b δ hd hg
    ∃ p q r t : ℝ, 0<p ∧ p<q ∧ q<r ∧ r<t ∧ 0<g p ∧ g q<0 ∧ 0<g r ∧ g t<0 :=
  original_uv_three_sign_reversals_of_exposure_means S B x a b δ hx ha hb hd hg hv hDist
    (original_pair_log_sample_integrable S x a b δ hd hg)
    (original_compliance_log_sample_integrable S x a b δ hx hd hg)
    (original_exposure_pair_and_compliance_log_mean S x a b δ hx hd hg)
    (original_exposure_pair_and_compliance_first_mean S x a b δ hx hd hg)

#print axioms original_compliance_gaps_area
#print axioms original_cumulative_eq_residual_difference
#print axioms original_cumulative_eq_corrected_difference
#print axioms original_signed_cumulative_eventually_positive_of_exposure_means
#print axioms original_uv_three_sign_reversals_of_exposure_means
#print axioms original_uv_three_sign_reversals
end
end SAQG.Full.Dynamics.MovingShearUVSignClosure
