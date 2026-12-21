import Release.MinkowskiSphericalFourier
import Release.SpatialPotentialCone
import Release.ScalarRetardedOscillator

/-! Bochner/Fubini bridge between the actual Fourier Duhamel convolution
and the spatial spherical time-local potential operator on L¹ Fourier
data. Every spatial shift has the exact elapsed-time radius. -/
namespace SAQG.Release.MinkowskiSphere
open MeasureTheory Set ScalarRetardedOscillator SpatialPotentialCone
open scoped FourierTransform Real Interval
noncomputable section
set_option maxHeartbeats 700000

def frequency (p : Space3) : ℝ := 2*Real.pi*‖p‖

def spectralProfile (F : Space3→ℂ) (U : Space3×ℝ→ℝ) (s : ℝ) (x : Space3) : ℂ :=
  𝓕⁻ (fun p => (U (p,s) : ℂ)*F p) x

theorem sine_bound (w d : ℝ) (hd : 0≤d) : ‖sine w d‖≤d := by
  rw [sine,norm_mul,Real.norm_of_nonneg hd,Real.norm_eq_abs]
  exact mul_le_of_le_one_right hd (Real.abs_sinc_le_one _)

theorem spectralProfile_integrable (F : Space3→ℂ) (hF : Integrable F)
    (U : Space3×ℝ→ℝ) (hU : Continuous U) (s C : ℝ) (hB : ∀ p, ‖U (p,s)‖≤C) :
    Integrable (fun p => (U (p,s) : ℂ)*F p) := by
  apply (hF.norm.const_mul C).mono'
  · have hc : Continuous (fun p : Space3 => (U (p,s) : ℂ)) :=
      Complex.continuous_ofReal.comp (hU.comp (continuous_id.prodMk continuous_const))
    exact hc.aestronglyMeasurable.mul hF.aestronglyMeasurable
  · exact ae_of_all _ fun p=>by
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hB p) (norm_nonneg _)

theorem spectralProfile_bound (F : Space3→ℂ) (hF : Integrable F)
    (U : Space3×ℝ→ℝ) (hU : Continuous U) (s C : ℝ) (hB : ∀ p, ‖U (p,s)‖≤C)
    (x : Space3) : ‖spectralProfile F U s x‖≤C*∫ p, ‖F p‖ := by
  have hi := spectralProfile_integrable F hF U hU s C hB
  unfold spectralProfile
  rw [Real.fourierInv_eq']
  change ‖∫ p, planeChar p x*((U (p,s) : ℂ)*F p)‖≤_
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  have h := integral_mono (hi.norm) (hF.norm.const_mul C) (fun p=>by
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hB p) (norm_nonneg _))
  simpa only [norm_mul,norm_planeChar,one_mul] using h

private theorem spectral_time_product_integrable (F : Space3→ℂ) (hF : Integrable F)
    (U : Space3×ℝ→ℝ) (hU : Continuous U) (V : ℝ→ℝ) (hV : Measurable V)
    (t B C : ℝ) (ht : 0≤t) (hB₀ : 0≤B)
    (hB : ∀ s∈Icc 0 t, ‖V s‖≤B) (hC : ∀ s∈Icc 0 t, ∀ p, ‖U (p,s)‖≤C)
    (x : Space3) :
    Integrable (fun z : ℝ×Space3 =>
      ((sine (frequency z.2) (t-z.1)*V z.1*U (z.2,z.1):ℝ):ℂ)*(planeChar z.2 x*F z.2))
      ((volume.restrict (Ioc (0:ℝ) t)).prod volume) := by
  let R := fun (s : ℝ) (p : Space3) => sine (frequency p) (t-s)*V s*U (p,s)
  let J := fun (s : ℝ) (p : Space3) => (R s p:ℂ)*(planeChar p x*F p)
  let μ := volume.restrict (Ioc (0:ℝ) t)
  have hμ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hJ : Integrable (fun z : ℝ×Space3 => J z.1 z.2) (μ.prod volume) := by
    apply ((hF.comp_snd μ).norm.const_mul (t*B*C)).mono'
    · have hp : Continuous (fun z : ℝ×Space3 => planeChar z.2 x) := by unfold planeChar; fun_prop
      have hs : Continuous (fun z : ℝ×Space3 => sine (frequency z.2) (t-z.1)) := by
        unfold sine frequency
        exact (continuous_const.sub continuous_fst).mul (Real.continuous_sinc.comp (by fun_prop))
      have hu : Continuous (fun z : ℝ×Space3 => U (z.2,z.1)) :=
        hU.comp (continuous_snd.prodMk continuous_fst)
      have H : Measurable (fun z : ℝ×Space3 => R z.1 z.2) :=
        (hs.measurable.mul (hV.comp measurable_fst)).mul hu.measurable
      exact ((Complex.continuous_ofReal.measurable.comp H).aestronglyMeasurable).mul
        (hp.aestronglyMeasurable.mul (hF.comp_snd μ).aestronglyMeasurable)
    · have hh : ∀ᵐ s ∂μ, s∈Ioc (0:ℝ) t := ae_restrict_mem measurableSet_Ioc
      have hA : ∀ᵐ z : ℝ×Space3 ∂μ.prod volume, z.1∈Ioc (0:ℝ) t :=
        (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=(volume : Measure Space3))).tendsto_ae.eventually hh
      filter_upwards [hA] with z hz
      have hz' : z.1∈Icc (0:ℝ) t := ⟨hz.1.le,hz.2⟩
      have hsin : ‖sine (frequency z.2) (t-z.1)‖≤t :=
        (sine_bound _ _ (by linarith [hz.2])).trans (by linarith [hz.1])
      have H := mul_le_mul (mul_le_mul hsin (hB _ hz') (norm_nonneg _) ht)
        (hC z.1 hz' z.2) (norm_nonneg (U (z.2,z.1))) (mul_nonneg ht hB₀)
      have hR : ‖R z.1 z.2‖≤t*B*C := by simpa only [R,norm_mul] using H
      simpa only [J,norm_mul,Complex.norm_real,norm_planeChar,one_mul] using
        (mul_le_mul_of_nonneg_right hR (norm_nonneg (F z.2)))
  exact hJ

private theorem spectral_time_integral_left (F : Space3→ℂ) (R : ℝ→Space3→ℝ)
    (t : ℝ) (ht : 0≤t) (x : Space3) :
    𝓕⁻ (fun p => ((∫ s in 0..t, R s p : ℝ):ℂ)*F p) x =
      ∫ p : Space3, ∫ s in Ioc (0:ℝ) t, (R s p:ℂ)*(planeChar p x*F p) := by
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  apply ae_of_all
  intro p
  change planeChar p x*(((∫ s in 0..t, R s p : ℝ):ℂ)*F p) =
    ∫ s in Ioc (0:ℝ) t, (R s p:ℂ)*(planeChar p x*F p)
  rw [intervalIntegral.integral_of_le ht,← integral_complex_ofReal]
  rw [integral_mul_const]
  ring

private theorem spectral_time_slice_eq (F : Space3→ℂ)
    (U : Space3×ℝ→ℝ) (V : ℝ→ℝ) (t s : ℝ) (x : Space3)
    (hF : Integrable (fun p => (U (p,s):ℂ)*F p)) :
    (∫ p : Space3, ((sine (frequency p) (t-s)*V s*U (p,s):ℝ):ℂ)*(planeChar p x*F p)) =
      SpatialPotentialCone.slice unitSphereLaw (spectralProfile F U) V t x s := by
  let A : Space3→ℂ := fun p => (U (p,s):ℂ)*F p
  change _ = ((t-s)*V s : ℝ) •
    ∫ ω : Surface3, 𝓕⁻ A (x-(t-s) • (ω:Space3)) ∂unitSphereLaw
  rw [average_fourierInv A hF x (t-s),Real.fourierInv_eq']
  change _ = (((t-s)*V s : ℝ):ℂ) *
    ∫ p, planeChar p x * ((Real.sinc (2*Real.pi*‖p‖*(t-s)):ℂ)*A p)
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  simp only [sine,frequency,Complex.ofReal_mul,A]
  ring

theorem spectral_duhamel_exchange (F : Space3→ℂ) (hF : Integrable F)
    (U : Space3×ℝ→ℝ) (hU : Continuous U) (V : ℝ→ℝ) (hV : Measurable V)
    (t B C : ℝ) (ht : 0≤t) (hB₀ : 0≤B) (_hC₀ : 0≤C)
    (hB : ∀ s∈Icc 0 t, ‖V s‖≤B) (hC : ∀ s∈Icc 0 t, ∀ p, ‖U (p,s)‖≤C)
    (x : Space3) :
    𝓕⁻ (fun p => ((∫ s in 0..t, sine (frequency p) (t-s)*V s*U (p,s) : ℝ):ℂ)*F p) x =
    spatialDuhamel unitSphereLaw (spectralProfile F U) V t x := by
  let R := fun (s : ℝ) (p : Space3) => sine (frequency p) (t-s)*V s*U (p,s)
  let J := fun (s : ℝ) (p : Space3) => (R s p:ℂ)*(planeChar p x*F p)
  let μ := volume.restrict (Ioc (0:ℝ) t)
  have hJ : Integrable (fun z : ℝ×Space3 => J z.1 z.2) (μ.prod volume) :=
    spectral_time_product_integrable F hF U hU V hV t B C ht hB₀ hB hC x
  calc
    _ = ∫ p : Space3, ∫ s : ℝ, J s p ∂μ := spectral_time_integral_left F R t ht x
    _ = ∫ s : ℝ, ∫ p : Space3, J s p ∂volume ∂μ := integral_integral_swap hJ.swap
    _ = _ := by
      rw [spatialDuhamel,intervalIntegral.integral_of_le ht]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      exact spectral_time_slice_eq F U V t s x
        (spectralProfile_integrable F hF U hU s C (hC s ⟨hs.1.le,hs.2⟩))

#print axioms spectralProfile_integrable
#print axioms spectralProfile_bound
#print axioms spectral_duhamel_exchange
end
end SAQG.Release.MinkowskiSphere
