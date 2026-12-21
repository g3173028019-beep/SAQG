import Release.Section33ActualUnsubtractedCubic

/-! Squaring the original cubic coupling cancels the reciprocal optical
denominator. The same physical exchange density is polynomial in the
unmatched resolvent and the clamped h readback, with no fictitious
singularity from differentiating the released density separately. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 630000
open Set Filter MeasureTheory Complex
open scoped Topology ENNReal
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.RecordBandOptics
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredOpticalFromRegularity

theorem original_elastic_cubic_density_polynomial (F s : ℝ) (K : ℂ)
    (hF : F≠0) (hs : s≠0) (hK : K≠0) :
    (tidalCoupling F s K)^2 * opticalOfLip K =
      (9*F/Real.pi)*(uLip F s K).im*Complex.normSq (hLip F s K)*
        (3*(uLip F s K).re^2-(uLip F s K).im^2)^2 := by
  let U := uLip F s K
  let H := hLip F s K
  have HN : Complex.normSq H = Complex.normSq K/(F^2*s^2) := by
    unfold H hLip
    simp only [Complex.normSq_div,Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_ofReal,pow_two]
  have UI : U.im= -K.im/(F*s^2) := by
    unfold U uLip hLip
    have E : (F:ℂ)*(-(s:ℂ))=((-(F*s):ℝ):ℂ) := by push_cast; ring
    rw [E,←Complex.ofReal_neg]
    simp only [Complex.div_ofReal_im,Complex.sub_im,Complex.one_im,zero_sub,div_neg]
    field_simp [hF,hs]
  change (-3*F*Complex.normSq H*(3*U.re^2-U.im^2))^2*
      ((-2*K.im)/(2*Real.pi*Complex.normSq K)) =
    (9*F/Real.pi)*U.im*Complex.normSq H*(3*U.re^2-U.im^2)^2
  rw [HN,UI]
  field_simp [Real.pi_ne_zero, (Complex.normSq_pos.mpr hK).ne',hF,hs]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_actual_elastic_cubic_polynomial (S : SpectralPort ι)
    (M x a b δ s : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S))
    (hs : 4*lowest S x<s) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let K := fixedLip (clampedRepresentative S x a b) M (4*lowest S x) s
    let U := uLip F s K
    squareCutWeight S F M x a b s =
      (9*F/Real.pi)*U.im*Complex.normSq (hLip F s K)*(3*U.re^2-U.im^2)^2 := by
  intro Q F K U
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hδ hg).1
  have hlo : 0<4*lowest S x := by
    rw [lowest_eq S x hx]
    positivity [(loadedPort S x hx).positive (firstIndex S x hx)]
  have hK : K≠0 := (actual_fixed_lip S M x a b δ s hM hx ha hb hδ hg hv hd hs).2
  have E : halfDensity (clampedRepresentative S x a b) M (4*lowest S x) s=opticalOfLip K := by
    unfold halfDensity
    rw [ite_eq_left hs]
  unfold squareCutWeight actualSignedCutWeight
  change tidalCoupling F s K*(tidalCoupling F s K*halfDensity (clampedRepresentative S x a b) M
    (4*lowest S x) s)=_
  rw [E]
  rw [←mul_assoc,←pow_two,original_elastic_cubic_density_polynomial F s K hF.ne' (hlo.trans hs).ne' hK]

#print axioms original_elastic_cubic_density_polynomial
#print axioms original_actual_elastic_cubic_polynomial
end SAQG.Release.Section33
