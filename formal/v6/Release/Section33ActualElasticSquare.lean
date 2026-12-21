import Release.Section33ActualReleasedMoments
import Release.Section33SignedSpectralMoments
import Release.ActualReleaseCertificate
import Mathlib.MeasureTheory.Function.L2Space

/-! rev:square in the actual real L² of the unique released measure, not
an abstract substitute overlap. The physical cubic-signed transform
supplies the value L(0); the inverse-moment and variance inputs below
are proved for the very same clamped/released preparation. -/
namespace SAQG.Release.Section33
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.MeasuredTimelike SAQG.Release.HalfLineOptical
open SAQG.Release.MeasuredAllTimelike
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.RecordBandOptics
open SAQG.Release.ActualInverseMoments SAQG.Release.ActualInverseVariance
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.InverseMoments
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

theorem original_released_L2_cauchy_explicit
    (N : Measure ℝ) (g w : ℝ→ℝ) (G : Measurable g) (W : Measurable w)
    (Ig : Integrable (fun s=>g s^2) N) (Iw : Integrable (fun s=>w s^2) N) :
    (∫ s,g s*w s ∂N)^2≤(∫ s,g s^2 ∂N)*(∫ s,w s^2 ∂N) := by
  have gM := (memLp_two_iff_integrable_sq G.aestronglyMeasurable).2 Ig
  have wM := (memLp_two_iff_integrable_sq W.aestronglyMeasurable).2 Iw
  let gL := gM.toLp g
  let wL := wM.toLp w
  have innerRead (u v : ℝ→ℝ) (U : MemLp u 2 N) (V : MemLp v 2 N) :
      ⟪U.toLp u,V.toLp v⟫_ℝ=(∫ s,u s*v s ∂N) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [U.coeFn_toLp,V.coeFn_toLp] with y Y Z
    simp [Y,Z,mul_comm]
  have h := norm_inner_le_norm (𝕜:=ℝ) gL wL
  have E := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,← real_inner_self_eq_norm_sq gL,← real_inner_self_eq_norm_sq wL,
    Real.norm_eq_abs,sq_abs] at E
  dsimp only [gL,wL] at E
  rw [innerRead g w gM wM,innerRead g g gM gM,innerRead w w wM wM] at E
  simpa only [← pow_two] using E

private theorem probability_inverse_moment_pos (P : Measure ℝ) [IsProbabilityMeasure P]
    (a : ℝ) (A : 0<a) (Gap : ∀ᵐ y ∂P,a≤y) : 0<moment P 0 0 := by
  have M : Measurable (fun y : ℝ=>y⁻¹) := measurable_id.inv
  have I : Integrable (fun y : ℝ=>y⁻¹) P := by
    apply (integrable_const a⁻¹).mono' M.aestronglyMeasurable
    filter_upwards [Gap] with y Y
    have YY : 0<y := A.trans_le Y
    rw [Real.norm_of_nonneg (inv_nonneg.mpr YY.le)]
    exact (inv_le_inv₀ YY A).2 Y
  have H : Function.support (fun y : ℝ=>y⁻¹)=ᵐ[P] univ := by
    filter_upwards [Gap] with y Y
    simp [(A.trans_le Y).ne']
  have T : 0 < ∫ y : ℝ,y⁻¹ ∂P :=
    (integral_pos_iff_support_of_nonneg_ae (Gap.mono (fun _ y=>inv_nonneg.mpr (A.trans_le y).le)) I).2
      (by rw [measure_congr H,measure_univ]; norm_num)
  simpa [moment,kernel] using T

theorem original_actual_elastic_zero_bound_from_signed_readback
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (N : Measure ℝ)
    (hN : RetardedPresentation (mixedExposureShearMeasure S x a b δ hx hd hg) M
      (MixedInverse.physicalInertia (mixedExposureShearMeasure S x a b δ hx hd hg) M) N)
    (hSupp : N.restrict (Ioi (4*lowest S x))=N) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let P := normalizedActualClamped Q
    let F := MixedInverse.physicalInertia Q M
    let g := fun s=>tidalCoupling F s (fixedLip (clampedRepresentative S x a b) M (4*lowest S x) s)
    let I := moment P 0 0
    let J₂ := moment P 1 0
    signedResolvent N g 0 = -3*(cubicEuclideanU P 0)^3 →
      0<9*F*I^6/(J₂-I^2) ∧ 9*F*I^6/(J₂-I^2) ≤ ∫ y,g y^2 ∂N := by
  intro Q P F g I J₂ drive
  have F₀ : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg).1
  have Qnz : Q.mu univ≠0 := by
    intro h
    unfold F MixedInverse.physicalInertia at F₀
    simp [Measure.real_def,h] at F₀
  have : IsFiniteMeasure Q.mu := Q.finite
  have : IsProbabilityMeasure P := normalized_actual_clamped_probability Q Qnz
  have Pgap : ∀ᵐ y ∂P,Q.minGap≤y := Measure.ae_smul_measure Q.gap _
  have I₀ : 0<I := probability_inverse_moment_pos P Q.minGap Q.gap_pos Pgap
  have V₀ : 0<J₂-I^2 := actual_normalized_clamped_inverse_variance_strict S M x a b δ hM hx ha hb hd hg hv hDist
  obtain ⟨_,_,JInt,JVal⟩ :=
    inverse_moments_of_every_actual_retarded_presentation S M x a b δ hM hx ha hb hd hg N hN
  have gI := (original_actual_released_cubic_moments_finite S M x a b δ hM hx ha hb hd hg hv hDist N hN hSupp).2
  let w : ℝ→ℝ := fun y=>y⁻¹
  have wM : Measurable w := measurable_id.inv
  have W0 : (fun y=>w y^2)=kernel 1 0 := by
    funext y
    simp [w,kernel,pow_two]
  have wI : Integrable (fun y=>w y^2) N := by rwa [W0]
  have gM : Measurable g := by
    let K := fixedLip (clampedRepresentative S x a b) M (4*lowest S x)
    have hK : Measurable K := fixedLip_measurable _
      (actualClampedDensity_measurable S x a b).ennreal_toReal M (4*lowest S x)
    have hS : Measurable (fun s : ℝ=>-(s:ℂ)) := Complex.continuous_ofReal.measurable.neg
    have hH : Measurable (fun s=>hLip F s (K s)) := hK.div (measurable_const.mul hS)
    have hU : Measurable (fun s=>uLip F s (K s)) := (measurable_const.sub hH).div hS
    have hHsq := Complex.continuous_normSq.measurable.comp hH
    have hUre := Complex.continuous_re.measurable.comp hU
    have hUim := Complex.continuous_im.measurable.comp hU
    exact (measurable_const.mul hHsq).mul ((measurable_const.mul (hUre.pow_const 2)).sub (hUim.pow_const 2))
  have CS := original_released_L2_cauchy_explicit N g w gM wM gI wI
  have eqI : (∫ y,g y*w y ∂N)=signedResolvent N g 0 := by
    simp [signedResolvent,w,div_eq_mul_inv]
  have eqJ : (∫ y,w y^2 ∂N)=(J₂-I^2)/F := by
    rw [show (∫ y,w y^2 ∂N)=moment N 1 0 by unfold moment; rw [W0]]
    exact JVal
  have eqU : cubicEuclideanU P 0=I := by simp [cubicEuclideanU,signedResolvent,I,moment,kernel]
  rw [eqI,eqJ,drive,eqU] at CS
  constructor
  · positivity
  · apply (div_le_iff₀ V₀).2
    have cs := (le_div_iff₀ F₀).1
      (show (-3*I^3)^2≤((∫ y,g y^2 ∂N)*(J₂-I^2))/F by simpa [mul_div_assoc] using CS)
    nlinarith only [cs]

#print axioms original_released_L2_cauchy_explicit
#print axioms original_actual_elastic_zero_bound_from_signed_readback
end
end SAQG.Release.Section33
