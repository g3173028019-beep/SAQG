import Dynamics.MovingShearUVResidualAverage

/-! §30's actual occupied pair average has a uniform lower bound
after adding its measured first-order mass correction. The expectation
is on the original independent-load sampling measure. -/
namespace SAQG.Full.Dynamics.MovingShearUVPairCorrected

open SAQG.Quantum SAQG.Release.MeasuredTimelike
open MovingShearUVActualPair MovingShearUVResidual MovingShearUVResidualBounds
open MovingShearUVResidualAverage MeasureTheory

noncomputable section
set_option maxHeartbeats 700000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_pair_mass_sum_integrable (S : SpectralPort ι) (x a b δ : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    Integrable (fun q : ResolvedPair => q.1.1+q.1.2) (actualSamples S x a b) := by
  have M : Measurable (fun q : ResolvedPair => q.1.1+q.1.2) :=
    (measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)
  refine (integrable_const (2*pairResidualCap S x a b)).mono' M.aestronglyMeasurable ?_
  filter_upwards [original_pair_sampler_mass_square_box S x a b δ hg] with q hq
  have h₁ := hq.1.2.trans (le_max_right 0
    (SAQG.Release.MixedKernelLog.ceilingMass S (max 0 (x+a+b))))
  have h₂ := hq.2.2.trans (le_max_right 0
    (SAQG.Release.MixedKernelLog.ceilingMass S (max 0 (x+a+b))))
  change ‖q.1.1+q.1.2‖ ≤ 2*pairResidualCap S x a b
  rw [Real.norm_of_nonneg (by linarith [hq.1.1,hq.2.1])]
  unfold pairResidualCap
  linarith only [h₁,h₂]

theorem original_pair_corrected_residual_integrable (S : SpectralPort ι) (x a b δ R : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hR : max 1 (8*pairResidualCap S x a b)≤R) :
    Integrable (fun q => pairLogResidual R q+(q.1.1+q.1.2)/R) (actualSamples S x a b) :=
  (original_pair_log_residual_integrable S x a b δ R hd hg hR).add
    ((original_pair_mass_sum_integrable S x a b δ hd hg).div_const R)

theorem original_pair_corrected_residual_average_lower (S : SpectralPort ι) (x a b δ R : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (hR : max 1 (8*pairResidualCap S x a b)≤R) :
    -(8*(pairResidualCap S x a b)^2/R^2)*(a*b) ≤
      ∫ q, pairLogResidual R q+(q.1.1+q.1.2)/R ∂actualSamples S x a b := by
  let B := pairResidualCap S x a b
  have hR8 : 8*B≤R := (le_max_right _ _).trans hR
  have hx : ∀ᵐ q ∂actualSamples S x a b,
      -(8*B^2/R^2) ≤ pairLogResidual R q+(q.1.1+q.1.2)/R := by
    filter_upwards [original_pair_sampler_mass_square_box S x a b δ hg] with q hq
    let m := Real.sqrt q.1.1
    let n := Real.sqrt q.1.2
    have hm : 0<m := Real.sqrt_pos.mpr (hd.trans_le hq.1.1)
    have hn : 0<n := Real.sqrt_pos.mpr (hd.trans_le hq.2.1)
    have hs : m^2+n^2=q.1.1+q.1.2 := by
      unfold m n
      rw [Real.sq_sqrt (hd.le.trans hq.1.1),Real.sq_sqrt (hd.le.trans hq.2.1)]
    have b₁ : q.1.1≤B := hq.1.2.trans (le_max_right _ _)
    have b₂ : q.1.2≤B := hq.2.2.trans (le_max_right _ _)
    let D := q.1.1+q.1.2
    have hD : 0≤D := by unfold D; linarith [hq.1.1,hq.2.1]
    have hDB : D≤2*B := by unfold D; linarith only [b₁,b₂]
    have hcut : 4*(m^2+n^2)≤R := by
      rw [show m^2+n^2=D from hs]
      linarith only [hDB,hR8]
    have E := original_pair_cutoff_residual_lower m n R hm hn hcut
    change -(m^2+n^2)/R-2*(m^2+n^2)^2/R^2 ≤ pairLogResidual R q at E
    rw [show m^2+n^2=D from hs,neg_div] at E
    have Q : 2*D^2≤8*B^2 := by
      have P : D^2≤(2*B)^2 := pow_le_pow_left₀ hD hDB 2
      nlinarith only [P]
    have H := div_le_div_of_nonneg_right Q (sq_nonneg R)
    change -(8*B^2/R^2) ≤ pairLogResidual R q+D/R
    linarith only [E,H]
  have E := integral_mono_ae (integrable_const (-(8*B^2/R^2)))
    (original_pair_corrected_residual_integrable S x a b δ R hd hg hR) hx
  rw [integral_const,actualSamples_area S x a b ha hb,smul_eq_mul] at E
  simpa only [B,mul_comm (a*b)] using E

#print axioms original_pair_mass_sum_integrable
#print axioms original_pair_corrected_residual_integrable
#print axioms original_pair_corrected_residual_average_lower
end
end SAQG.Full.Dynamics.MovingShearUVPairCorrected
