import Foundation.GaussianContact
import Foundation.FrequencyResolvent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Laplace transform of the measured dilation spectrum

The Fourier frequency is angular (no missing 2π). Given the **actual**
cosine spectral-density identity, the shifted multiplication resolvent
has the exact Gaussian/sech matrix element. This file proves all
integration and denominator steps; the Fourier intertwiner that
supplies the spectral-density identity is a separate construction.
-/

set_option autoImplicit false
namespace SAQG.Foundation.LaplaceResolvent
open MeasureTheory Filter Set
open ContactAnalysis FrequencyResolvent GaussianContact AreaHilbert

theorem laplace_cos {b : ℝ} (hb : 0 < b) (k : ℝ) :
    (∫ t in Ioi (0:ℝ), Real.exp (-b*t)*Real.cos (k*t)) = b/(b^2+k^2) := by
  let a : ℂ := (-b : ℝ) + (k : ℂ)*Complex.I
  have ha : a.re < 0 := by simpa [a] using neg_neg_of_pos hb
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  have he := integral_exp_mul_complex_Ioi ha 0
  have hreal := congrArg Complex.re he
  change (∫ t in Ioi (0:ℝ), Complex.exp (a*(t:ℂ))).re =
    (-Complex.exp (a*(0:ℂ))/a).re at hreal
  have hrealInt := integral_re hi
  simp only [RCLike.re_eq_complex_re] at hrealInt
  rw [← hrealInt] at hreal
  have h₁ (t : ℝ) : (Complex.exp (a*(t:ℂ))).re = Real.exp (-b*t)*Real.cos (k*t) := by
    simp [Complex.exp_re,a]
  simp_rw [h₁] at hreal
  simpa [a, Complex.div_re, Complex.normSq_apply, pow_two] using hreal

/-- Transfer from an arbitrary exact spectral density D≥0 in L¹.
No Gaussian profile or normalization is assumed for D in this step.
Plugging in the actual Fourier density requires its dilation identity. -/
theorem spectral_density_laplace_identity
    {b : ℝ} (hb : 0 < b) (D C : ℝ → ℝ) (hD : Integrable D)
    (hC : ∀ t, C t = ∫ k, D k*Real.cos (k*t)) :
    (∫ t in Ioi (0:ℝ), Real.exp (-b*t)*C t) =
      ∫ k, D k*(b/(b^2+k^2)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F := fun t k : ℝ => Real.exp (-b*t)* (D k*Real.cos (k*t))
  have hp : Integrable (Function.uncurry F) (μ.prod volume) := by
    have hbint : Integrable (fun t : ℝ => Real.exp (-b*t)) μ := exp_neg_integrableOn_Ioi 0 hb
    have hint := hbint.mul_prod hD.norm
    refine hint.mono' ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop :
        Continuous (fun p : ℝ × ℝ => Real.exp (-b*p.1)))).mul
        ((hD.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).mul (Continuous.aestronglyMeasurable
          (by fun_prop : Continuous (fun p : ℝ × ℝ => Real.cos (p.2*p.1)))))
    · filter_upwards with p
      change ‖Real.exp (-b*p.1)*(D p.2*Real.cos (p.2*p.1))‖ ≤ Real.exp (-b*p.1)*‖D p.2‖
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)) (Real.exp_pos _).le
  calc
    _ = ∫ t in Ioi (0:ℝ), ∫ k, F t k := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => by simp [F,hC,integral_const_mul])
    _ = ∫ k, ∫ t in Ioi (0:ℝ), F t k := integral_integral_swap hp
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun k => by
        have he (t : ℝ) : F t k = D k * (Real.exp (-b*t)*Real.cos (k*t)) := by unfold F; ring
        simp_rw [he]
        rw [integral_const_mul,laplace_cos hb])

/-- If the input frequency state's cosine transform is the measured
spatial ACF, this gives the article's actual continuum kernel. -/
theorem frequency_density_resolvent_formula
    {lam b w : ℝ} (hl : 0 < lam) (hb : 0 < b) (hw : 0 < w) (a₁ a₂ : ℝ)
    (D : ℝ → ℝ) (hD : Integrable D)
    (hC : ∀ t, correlation a₁ a₂ w t = ∫ k, D k*Real.cos (k*t)) :
    (∫ k : ℝ, D k/(lam*k^2 + lam*b^2)) =
      bindingKernel lam b (a₁^2+a₂^2) w := by
  have he := spectral_density_laplace_identity hb D (correlation a₁ a₂ w) hD hC
  unfold bindingKernel overlapIntegral
  simp_rw [correlation_explicit hw] at he
  have hh (t : ℝ) : Real.exp (-b*t) * (sech t * Real.exp (-((a₁^2+a₂^2)*(1-sech t))/(4*w^2))) =
      weight b (a₁^2+a₂^2) w t := by
    unfold weight slipFactor
    rw [← mul_assoc]
    congr 1
    congr 1
    ring
  simp_rw [hh] at he
  rw [he, div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall (fun k => by
    have hp : 0 < b^2+k^2 := by positivity
    have hden : 0 < lam*k^2+lam*b^2 := by positivity
    field_simp
    ring)


/-- The literal L² resolvent pairing is the integral of its squared
spectral state with the actual denominator. -/
theorem frequency_state_pairing {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d)
    (chi : LogL2) :
    inner ℂ chi (input lam d ((shiftedOperator hl hd).symm chi)) =
      ((∫ k : ℝ, (‖chi k‖^2/(lam*k^2 + d) : ℝ)) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shiftedOperator_inverse_formula hl hd chi] with k hk
  rw [hk, RCLike.inner_apply']
  change star (chi k) * ((complexWeight lam d k)⁻¹ * chi k) =
    (‖chi k‖^2/(lam*k^2+d) : ℝ)
  have he : star (chi k)*chi k = ((‖chi k‖^2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
  calc
    _ = (star (chi k)*chi k)*(complexWeight lam d k)⁻¹ := by ring
    _ = _ := by rw [he]; simp [complexWeight, frequencyWeight, div_eq_mul_inv]

/-- Original spin-independent one-contact spectral test. The only
remaining premise is that this particular χ is the angular-frequency
state of the physical shifted Gaussian, expressed without ambiguity
as the exact cosine autocorrelation. -/
theorem exact_kernel_from_fourier_autocorrelation {lam d w : ℝ}
    (hl : 0 < lam) (hd : 0 < d) (hw : 0 < w) (a₁ a₂ : ℝ)
    (chi : LogL2)
    (hC : ∀ t, correlation a₁ a₂ w t = ∫ k, ‖chi k‖^2 * Real.cos (k*t)) :
    inner ℂ chi (input lam d ((shiftedOperator hl.le hd).symm chi)) =
      (physicalGapKernel lam d (a₁^2+a₂^2) w : ℂ) := by
  let b := Real.sqrt (d/lam)
  have hb : 0 < b := Real.sqrt_pos.2 (div_pos hd hl)
  have he : lam*b^2 = d := by
    dsimp [b]
    rw [Real.sq_sqrt (div_nonneg hd.le hl.le), mul_comm lam, div_mul_cancel₀ _ hl.ne']
  have hD : Integrable (fun k => ‖chi k‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable chi)).1 (Lp.memLp chi)
  have hs := frequency_density_resolvent_formula hl hb hw a₁ a₂ _ hD hC
  rw [he] at hs
  rw [frequency_state_pairing, integral_complex_ofReal]
  unfold physicalGapKernel
  exact congrArg (fun x : ℝ => (x : ℂ)) hs

end SAQG.Foundation.LaplaceResolvent
