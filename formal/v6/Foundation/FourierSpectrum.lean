import Foundation.AngularFourier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Classical and Hilbert Fourier representatives agree on L¹∩L²
This bridges visible coefficient formulas to the actual Hilbert
Fourier transform; it is not a claim about a classical integral on
all L² vectors.
-/
set_option autoImplicit false
namespace SAQG.Foundation.FourierSpectrum
open MeasureTheory Filter Set
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap
open AreaHilbert AngularFourier

theorem fourier_integral_pairing (f g : ℝ → ℂ)
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x : ℝ, (𝓕 f x) * g x) = ∫ x : ℝ, f x * (𝓕 g x) := by
  have hpair : Continuous (fun p : ℝ×ℝ => (innerₗ ℝ) p.1 p.2) := by
    change Continuous (fun p : ℝ × ℝ => p.2*p.1)
    fun_prop
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) Real.continuous_fourierChar hpair hf hg
  have hsymm : (innerₗ ℝ).flip = innerₗ ℝ := by ext; simp
  rw [hsymm] at h
  exact h

theorem fourier_L1_L2_ae (f : LogL2) (hf : Integrable (f : ℝ → ℂ)) :
    (↑(Lp.fourierTransformₗᵢ ℝ ℂ f) : ℝ → ℂ) =ᵐ[volume] 𝓕 (f : ℝ → ℂ) := by
  have hh : LocallyIntegrable (𝓕 (f : ℝ → ℂ)) volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf).locallyIntegrable
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).locallyIntegrable (by norm_num)) hh
  intro g hgd hgc
  let gC : ℝ → ℂ := fun x => g x
  have hcc : ContDiff ℝ (⊤ : ℕ∞) gC := Complex.ofRealCLM.contDiff.comp hgd
  have hcp : HasCompactSupport gC := hgc.comp_left Complex.ofReal_zero
  let G := hcp.toSchwartzMap hcc
  have hg : Integrable gC := hcc.continuous.integrable_of_hasCompactSupport hcp
  have he := congrArg (fun w : 𝓢'(ℝ, ℂ) => w G)
    (Lp.fourier_toTemperedDistribution_eq f)
  change (𝓕 (Lp.toTemperedDistribution f)) G = Lp.toTemperedDistribution (Lp.fourierTransformₗᵢ ℝ ℂ f) G at he
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply] at he
  change (∫ x, g x • (↑(Lp.fourierTransformₗᵢ ℝ ℂ f) : ℝ → ℂ) x) = ∫ x, g x • 𝓕 (f : ℝ → ℂ) x
  rw [show (∫ x, g x • (↑(Lp.fourierTransformₗᵢ ℝ ℂ f) : ℝ → ℂ) x) = ∫ x, G x • (↑(Lp.fourierTransformₗᵢ ℝ ℂ f) : ℝ → ℂ) x from rfl, ← he]
  have hp := fourier_integral_pairing (f : ℝ → ℂ) gC hf hg
  calc
    _ = ∫ x, (f : ℝ → ℂ) x * 𝓕 gC x := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        change (𝓕 G) x • (f : ℝ → ℂ) x = (f : ℝ → ℂ) x * 𝓕 gC x
        rw [smul_eq_mul, mul_comm]
        congr 1)
    _ = _ := hp.symm.trans (integral_congr_ae
      (Eventually.of_forall (fun x => by unfold gC; rw [Complex.real_smul, mul_comm])))

theorem shifted_L1 (f : LogL2) (hf : Integrable (f : ℝ → ℂ)) (t : ℝ) :
    Integrable ((logShift t f : LogL2) : ℝ → ℂ) := by
  exact ((shift_measure_preserving t).integrable_comp_of_integrable hf).congr
    (Lp.coeFn_compMeasurePreserving f (shift_measure_preserving t)).symm

/-- Parseval identifies the actual cosine-spectrum density of the
ordinary Fourier integral on each admissible angular slice. -/
theorem scalar_cosine_identity (f : LogL2) (hf : Integrable (f : ℝ → ℂ)) (t : ℝ) :
    (∫ u : ℝ, (star (f u) * f (u+t)).re) =
      ∫ ω : ℝ, ‖𝓕 (f : ℝ → ℂ) ω‖^2 * Real.cos (2*Real.pi*t*ω) := by
  let s := logShift t f
  let T := Lp.fourierTransformₗᵢ ℝ ℂ
  have hpair : inner ℂ (T f) (T s) = inner ℂ f s := T.inner_map_map f s
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hpair
  have hi := congrArg Complex.re hpair
  have h₁ := integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (T f) (T s))
  have h₂ := integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f s)
  simp only [RCLike.re_eq_complex_re] at h₁ h₂
  rw [← h₁,← h₂] at hi
  have he : s =ᵐ[volume] (fun u => f (u+t)) :=
    Lp.coeFn_compMeasurePreserving f (shift_measure_preserving t)
  calc
    _ = ∫ u, (inner ℂ (f u) (s u)).re := by
      apply integral_congr_ae
      filter_upwards [he] with u hu
      rw [hu, RCLike.inner_apply']; rfl
    _ = ∫ ω, (inner ℂ (T f ω) (T s ω)).re := hi.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [fourier_L1_L2_ae f hf, fourier_L1_L2_ae s (shifted_L1 f hf t)] with ω hfa hsa
      rw [hfa,hsa, Real.fourier_congr_ae he, rightShift_fourier, RCLike.inner_apply']
      let A := 𝓕 (f : ℝ → ℂ) ω
      have hm : star A*A = ((‖A‖^2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
      change (star A*(Complex.exp (((2*Real.pi*(t*ω) : ℝ) : ℂ)*Complex.I)*A)).re = _
      rw [show star A*(Complex.exp (((2*Real.pi*(t*ω) : ℝ) : ℂ)*Complex.I)*A) =
        (star A*A)*Complex.exp (((2*Real.pi*(t*ω) : ℝ) : ℂ)*Complex.I) by ring, hm]
      simp only [Complex.exp_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, sub_zero, mul_one, add_zero, Real.exp_zero, one_mul]
      congr 2
      ring

end SAQG.Foundation.FourierSpectrum
