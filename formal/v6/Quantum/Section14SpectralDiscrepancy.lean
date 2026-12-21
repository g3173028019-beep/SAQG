import Quantum.Section14SpectralRatio
import Quantum.Section14SpectralPositivity

/-! The same measured spectral average has a strict discrepancy for
any nonzero anisotropy gap. No expansion truncation or coupling
lower bound is needed to obtain its sign. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Set Filter MeasureTheory
namespace SAQG.Quantum
open SAQG.Full.Dynamics

theorem section14CompactSpectral_weight_le (μ : Measure ℝ)
    (a b L x Δ : ℝ) (hw : Integrable (fun y => (x+y)⁻¹) μ)
    (hPos : ∀ᵐ y ∂μ, 0 < x+y) :
    section14CompactSpectralNumerator μ a b L x Δ ≤ inverseGuideMoment μ 1 x := by
  let w (y : ℝ) := (x+y)⁻¹
  let r (y : ℝ) := (Real.sinc (section14CouplingAtMass a b L (x+y)*Δ/2))^2
  have hR : Measurable r := by unfold r section14CouplingAtMass; fun_prop
  have hW : Measurable w := by unfold w; fun_prop
  have hBound : ∀ᵐ y ∂μ, 0 ≤ w y*r y ∧ w y*r y ≤ w y := by
    filter_upwards [hPos] with y hy
    have hw0 : 0 ≤ w y := inv_nonneg.mpr hy.le
    have hn : 0 ≤ r y := by unfold r; positivity
    have hr : r y ≤ 1 := by
      let z := section14CouplingAtMass a b L (x+y)*Δ/2
      have hh : |Real.sinc z| ≤ |(1:ℝ)| := by simpa only [abs_one] using Real.abs_sinc_le_one z
      simpa only [one_pow] using (sq_le_sq.mpr hh)
    exact ⟨mul_nonneg hw0 hn,mul_le_of_le_one_right hw0 hr⟩
  have hI : Integrable (fun y => w y*r y) μ := by
    refine hw.mono' (hW.mul hR).aestronglyMeasurable ?_
    filter_upwards [hBound] with y hy
    simpa only [Real.norm_eq_abs,abs_of_nonneg hy.1] using hy.2
  have hi := integral_mono_ae hI hw (hBound.mono (fun _ h => h.2))
  simpa only [section14CompactSpectralNumerator,inverseGuideMoment,pow_one,w,r] using hi

theorem section14ActualSpectralRatio_strict_anisotropy (P : Support ℝ)
    (a b L x δ Δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) (hΔ : Δ ≠ 0) :
    let μ := section14ExposedGapLaw P a b δ hδ hg
    let W := inverseGuideMoment μ 1 x
    section14CompactSpectralNumerator μ a b L x Δ / W / (section14Sinhc Δ)^2 < 1 := by
  let μ := section14ExposedGapLaw P a b δ hδ hg
  let W := inverseGuideMoment μ 1 x
  have hReg : 0 < x+guideF P 0 := add_pos_of_nonneg_of_pos hx (section14GuideEdge_pos P δ hδ hg)
  have hW : 0 < W := section14ExposedGapLaw_moment_pos P x a b δ 1 hx ha hb hδ hg
  have hPos : ∀ᵐ y ∂μ, 0 < x+y := by
    filter_upwards [section14ExposedGapLaw_support P a b δ hδ hg] with y hy
    linarith only [hReg,hy]
  have hI := section14ExposedGapLaw_reciprocal_integrable P x a b δ hδ hg hReg 1
  simp only [pow_one] at hI
  have hC := section14CompactSpectral_weight_le μ a b L x Δ hI hPos
  have hM : 1 < (section14Sinhc Δ)^2 := by
    have hh := compact_orientation_strictly_smaller Δ 0 hΔ
    simpa only [zero_mul,zero_div,Real.sinc_zero,one_pow,section14Sinhc,if_neg hΔ] using hh
  change section14CompactSpectralNumerator μ a b L x Δ / W / (section14Sinhc Δ)^2 < 1
  apply (div_lt_iff₀ (lt_trans zero_lt_one hM)).2
  rw [one_mul]
  exact ((div_le_iff₀ hW).2 (by simpa only [one_mul] using hC)).trans_lt hM

#print axioms section14CompactSpectral_weight_le
#print axioms section14ActualSpectralRatio_strict_anisotropy
end SAQG.Quantum
