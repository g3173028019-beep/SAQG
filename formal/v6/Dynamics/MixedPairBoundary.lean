import Dynamics.MixedPairMeasure
import Dynamics.PairDensity
import Release.PrincipalValue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Lower-lip boundary of the single verified matched-port pair measure
(dsp:inverse and dsp:unequal). Absolute continuity and the weighted tail
are consequences of the physical construction. The pointwise assumption
is only local regularity of the chosen representative at the probed
energy. The global dispersion contour and threshold regularity are not
inferred from it. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum Complex
open scoped ENNReal MeasureTheory Topology
namespace SAQG.Full.Dynamics

open SAQG.Release

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pairSpectrum_ac (m n W : ℝ) (hm : 0 < m) (hn : 0 < n) :
    pairSpectrumMeasure m n W ≪ (volume : Measure ℝ) := by
  rw [pair_spectrum_density m n W hm hn]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

theorem loadedFixedMeasure_ac (S : SpectralPort ι) (c δ : ℝ) (hc : 0 ≤ c)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    (loadedFixedMeasure S c δ hc hd hg).mu ≪ (volume : Measure ℝ) := by
  change (∑ ij : ι×ι, (loadedSingleMeasure S c hc ij.1 ij.2).mu) ≪ _
  rw [← Measure.sum_fintype]
  apply Measure.absolutelyContinuous_sum_left
  intro ij
  exact pairSpectrum_ac _ _ _ (loadedPairMass_pos S c hc ij.1)
    (loadedPairMass_pos S c hc ij.2)

/-- The two positive branch densities survive the genuine measurable
exposure mixture: there are no singular or atomic extra states. -/
theorem mixedExposure_ac (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    (mixedExposureShearMeasure S x a b δ hx hd hg).mu ≪ (volume : Measure ℝ) := by
  refine Measure.AbsolutelyContinuous.mk (fun A hA hn => ?_)
  change ((exposureMeasure a b).bind (exposurePairKernel S x a b δ)) A = 0
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  have H : ∀ᵐ q ∂exposureMeasure a b, exposurePairKernel S x a b δ q A = 0 := by
    filter_upwards [exposure_support_inner a b] with q hq
    have hc : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
    rw [exposurePairKernel_exact S x a b δ hx hd hg q hq.1 hq.2]
    exact (loadedFixedMeasure_ac S _ δ hc hd hg) hn
  rw [lintegral_congr_ae H,lintegral_zero]

def spectralDensity (P : PositiveShearMeasure) (t : ℝ) : ℝ := (P.mu.rnDeriv volume t).toReal

theorem spectralDensity_measurable (P : PositiveShearMeasure) :
    Measurable (spectralDensity P) := (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem spectralDensity_integrable (P : PositiveShearMeasure) : Integrable (spectralDensity P) := by
  have := P.finite
  exact integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
    ((Measure.lintegral_rnDeriv_le (μ:=P.mu) (ν:=volume)).trans_lt (measure_lt_top _ _)).ne

/-- Exact measure recovery from the physically constructed kernel, not a
new density that is merely fitted to the static data. -/
theorem spectralDensity_recovers (P : PositiveShearMeasure)
    (hAc : P.mu ≪ (volume : Measure ℝ)) :
    volume.withDensity (fun t => ENNReal.ofReal (spectralDensity P t)) = P.mu := by
  have := P.finite
  rw [← Measure.withDensity_rnDeriv_eq P.mu volume hAc]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top P.mu volume] with t ht
  exact ENNReal.ofReal_toReal ht.ne

def weightedSpectralDensity (p : ℝ → ℝ) (t : ℝ) := t*p t

theorem weightedSpectralDensity_integrable_tail (P : PositiveShearMeasure)
    (p : ℝ → ℝ) (hp : p =ᵐ[volume] spectralDensity P) :
    Integrable (fun t => weightedSpectralDensity p t/(1+|t|)) :=
  Boundary.clamped_weighted_integrable p ((spectralDensity_integrable P).congr hp.symm)

def pairResponseComplex (P : PositiveShearMeasure) (M : ℝ) (ζ : ℂ) : ℂ :=
  ζ*((M/(32*Real.pi^2):ℝ):ℂ)*(∫ t, (t:ℂ)/((t:ℂ)+ζ) ∂P.mu)

/-- Same function as the verified square-momentum Euclidean response,
rather than a separately defined timelike model. -/
theorem pairResponseComplex_euclidean (P : PositiveShearMeasure) (M z : ℝ) :
    pairResponseComplex P M (z:ℂ) = ((z*(M/(32*Real.pi^2))*P.response z : ℝ):ℂ) := by
  unfold pairResponseComplex PositiveShearMeasure.response
  push_cast
  rw [← integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by push_cast; rfl)

theorem mixedPairComplex_euclidean (S : SpectralPort ι) (M x a b δ z : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hz : 0 ≤ z) :
    pairResponseComplex (mixedExposureShearMeasure S x a b δ hx hd hg) M (z:ℂ) =
      (pairKernelZ S.dynamics M x a b z : ℂ) := by
  rw [pairResponseComplex_euclidean,pairKernel_single_shear_measure S M x a b δ z hx hd hg hz]

theorem pair_resolvent_lip (P : PositiveShearMeasure) (M s ε : ℝ)
    (hAc : P.mu ≪ (volume : Measure ℝ))
    (p : ℝ → ℝ) (hp : p =ᵐ[volume] spectralDensity P) :
    pairResponseComplex P M (Boundary.denominator s ε 0) =
      Boundary.denominator s ε 0*((M/(32*Real.pi^2):ℝ):ℂ) *
        Boundary.stieltjes (weightedSpectralDensity p) s ε := by
  have := P.finite
  unfold pairResponseComplex Boundary.stieltjes
  congr 1
  rw [← integral_rnDeriv_smul hAc]
  apply integral_congr_ae
  filter_upwards [hp] with t ht
  rw [Complex.real_smul]
  have hD : (t:ℂ)+Boundary.denominator s ε 0 = Boundary.denominator s ε t := by
    unfold Boundary.denominator
    push_cast
    ring
  rw [hD]
  unfold weightedSpectralDensity spectralDensity at *
  rw [ht,Complex.ofReal_mul]
  ring

def pairLipValue (p : ℝ → ℝ) (M s r : ℝ) : ℂ :=
  (-(s:ℂ))*((M/(32*Real.pi^2):ℝ):ℂ) *
    ((PrincipalValue.principalValue (weightedSpectralDensity p) s r : ℝ) +
      (↑(Real.pi*weightedSpectralDensity p s):ℂ)*I)

/-- Real partner = symmetric PV, imaginary partner = the lower-lip
Plemelj coefficient, for the actual mixed pair measure at a regular
fixed energy. A density representative must be specified pointwise; a
Lebesgue-a.e. identity alone does not license evaluating it at s. -/
theorem mixedPair_full_lowerLip (S : SpectralPort ι) (M x a b δ s r L : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (p : ℝ → ℝ) (hpm : Measurable p)
    (hp : p =ᵐ[volume] spectralDensity (mixedExposureShearMeasure S x a b δ hx hd hg))
    (hr : 0 < r) (hL : 0 ≤ L)
    (hlip : ∀ y, |y-s| < r → |weightedSpectralDensity p y-weightedSpectralDensity p s| ≤ L*|y-s|) :
    Tendsto (fun ε : ℝ => pairResponseComplex
      (mixedExposureShearMeasure S x a b δ hx hd hg) M (Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ)) (𝓝 (pairLipValue p M s r)) := by
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  have hM : Measurable (weightedSpectralDensity p) := measurable_id.mul hpm
  have hW := weightedSpectralDensity_integrable_tail P p hp
  have hPV := PrincipalValue.stieltjes_full_boundary (weightedSpectralDensity p) s r L hr hL hM hlip hW
  have hD : Tendsto (fun ε => Boundary.denominator s ε 0) (𝓝[>] (0:ℝ)) (𝓝 (-(s:ℂ))) := by
    have hC : Continuous (fun ε => Boundary.denominator s ε 0) := by
      unfold Boundary.denominator
      fun_prop
    simpa [Boundary.denominator] using
      (hC.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds)
  have h := (hD.mul_const ((M/(32*Real.pi^2):ℝ):ℂ)).mul hPV
  refine h.congr' (Eventually.of_forall (fun ε => ?_))
  exact (pair_resolvent_lip P M s ε (mixedExposure_ac S x a b δ hx hd hg) p hp).symm

def clampedPairAbsorption (p : ℝ → ℝ) (M s : ℝ) : ℝ :=
  2*Real.pi*(M/(32*Real.pi^2))*s^2*p s

theorem pairLip_normalization (p : ℝ → ℝ) (M s r : ℝ) :
    -2*(pairLipValue p M s r).im = clampedPairAbsorption p M s := by
  simp only [pairLipValue,clampedPairAbsorption,weightedSpectralDensity,Complex.add_im,Complex.add_re,
    Complex.mul_im,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re]
  ring

theorem pairLip_nonzero (p : ℝ → ℝ) (M s r : ℝ) (hM : 0 < M) (hs : 0 < s) (hp : 0 < p s) :
    pairLipValue p M s r ≠ 0 := by
  have H : 0 < clampedPairAbsorption p M s := by unfold clampedPairAbsorption; positivity
  intro he
  rw [← pairLip_normalization p M s r,he,Complex.zero_im,mul_zero] at H
  exact lt_irrefl _ H

/-- Invert the genuine lower-lip response at a nonzero open channel.
No unsubtracted inverse dispersion or global absence of extra poles
is asserted. -/
theorem mixedPair_inverse_lowerLip (S : SpectralPort ι) (M x a b δ s r L : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (p : ℝ → ℝ) (hpm : Measurable p)
    (hp : p =ᵐ[volume] spectralDensity (mixedExposureShearMeasure S x a b δ hx hd hg))
    (hr : 0 < r) (hL : 0 ≤ L)
    (hlip : ∀ y, |y-s| < r → |weightedSpectralDensity p y-weightedSpectralDensity p s| ≤ L*|y-s|)
    (hM : 0 < M) (hs : 0 < s) (hOpen : 0 < p s) :
    Tendsto (fun ε : ℝ => ((pairResponseComplex
      (mixedExposureShearMeasure S x a b δ hx hd hg) M (Boundary.denominator s ε 0))⁻¹).im)
      (𝓝[>] (0:ℝ))
      (𝓝 (clampedPairAbsorption p M s/(2*Complex.normSq (pairLipValue p M s r)))) := by
  have H := (mixedPair_full_lowerLip S M x a b δ s r L hx hd hg p hpm hp hr hL hlip).inv₀
    (pairLip_nonzero p M s r hM hs hOpen)
  have T := Complex.continuous_im.continuousAt.tendsto.comp H
  have hIm : (pairLipValue p M s r)⁻¹.im =
      clampedPairAbsorption p M s/(2*Complex.normSq (pairLipValue p M s r)) := by
    rw [Complex.inv_im,← pairLip_normalization p M s r]
    have hn : Complex.normSq (pairLipValue p M s r) ≠ 0 := by
      simpa using pairLip_nonzero p M s r hM hs hOpen
    field_simp
  simpa only [Function.comp_def,hIm] using T

/-- Use the positive lower support bound to choose a density
representative that is literally zero below it. -/
def gapSpectralDensity (P : PositiveShearMeasure) (t : ℝ) : ℝ :=
  if P.minGap ≤ t then spectralDensity P t else 0

theorem gapSpectralDensity_measurable (P : PositiveShearMeasure) :
    Measurable (gapSpectralDensity P) := by
  unfold gapSpectralDensity
  exact (spectralDensity_measurable P).ite (measurableSet_Ici : MeasurableSet (Ici P.minGap))
    measurable_const

theorem gapSpectralDensity_ae (P : PositiveShearMeasure) :
    gapSpectralDensity P =ᵐ[volume] spectralDensity P := by
  have := P.finite
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ:=P.mu) volume P.gap] with t ht
  by_cases hh : P.minGap ≤ t
  · simp [gapSpectralDensity,hh]
  · have hzero : P.mu.rnDeriv volume t = 0 := Classical.byContradiction (fun hn => hh (ht hn))
    simp [gapSpectralDensity,spectralDensity,hh,hzero]

/-- Below the derived common threshold the actual mixed response is
silent, with no extra smoothness assumption. This lower bound need not
be the exact infimum of the visible pole support. -/
theorem mixedPair_silent_below_gap (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hs : s < 4*δ) :
    Tendsto (fun ε : ℝ => (pairResponseComplex
      (mixedExposureShearMeasure S x a b δ hx hd hg) M (Boundary.denominator s ε 0)).im)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  let p := gapSpectralDensity P
  let r := 4*δ-s
  have hsp : p s = 0 := by
    unfold p gapSpectralDensity
    exact ite_eq_right (not_le_of_gt hs)
  have hL : ∀ y, |y-s| < r → |weightedSpectralDensity p y-weightedSpectralDensity p s| ≤ 0*|y-s| := by
    intro y hy
    have hy' : y < 4*δ := by linarith [lt_of_le_of_lt (le_abs_self (y-s)) hy]
    have hyp : p y = 0 := by
      unfold p gapSpectralDensity
      exact ite_eq_right (not_le_of_gt hy')
    simp [weightedSpectralDensity,hsp,hyp]
  have T := mixedPair_full_lowerLip S M x a b δ s r 0 hx hd hg p
    (gapSpectralDensity_measurable P) (gapSpectralDensity_ae P) (sub_pos.2 hs) le_rfl hL
  have H : (pairLipValue p M s r).im = 0 := by
    have hz : clampedPairAbsorption p M s = 0 := by simp [clampedPairAbsorption,hsp]
    have h := pairLip_normalization p M s r
    rw [hz] at h
    linarith
  simpa only [Function.comp_def,H] using (Complex.continuous_im.continuousAt.tendsto.comp T)

#print axioms mixedExposure_ac
#print axioms mixedPairComplex_euclidean
#print axioms mixedPair_full_lowerLip
#print axioms mixedPair_inverse_lowerLip
#print axioms mixedPair_silent_below_gap
end SAQG.Full.Dynamics
