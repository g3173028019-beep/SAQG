import Quantum.Section14SpectralSlope

/-! For a nonempty measured rectangle the source's spectral
coefficient is not an independently asserted positive constant.
Both its positivity and strictly negative squared-load slope are
seen on the exact exposed guide measure. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace SAQG.Quantum
open SAQG.Full.Dynamics

theorem section14ExposedGapLaw_univ_pos (P : Support ℝ) (a b δ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    0 < section14ExposedGapLaw P a b δ hδ hg univ := by
  have he : 0 < exposureMeasure a b univ := by
    unfold exposureMeasure
    rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
      Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero]
    exact ENNReal.mul_pos_iff.2 ⟨ENNReal.ofReal_pos.2 ha,ENNReal.ofReal_pos.2 hb⟩
  unfold section14ExposedGapLaw
  rw [Measure.map_apply section14ExposedShift_measurable MeasurableSet.univ,
    preimage_univ,section14ExposureBase,← univ_prod_univ,Measure.prod_prod,guide_measure_unit,mul_one]
  exact he

theorem section14ExposedGapLaw_moment_pos (P : Support ℝ) (x a b δ : ℝ) (n : ℕ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    0 < inverseGuideMoment (section14ExposedGapLaw P a b δ hδ hg) n x := by
  let μ := section14ExposedGapLaw P a b δ hδ hg
  let w (y : ℝ) := ((x+y)⁻¹)^n
  have hD : 0 < x+guideF P 0 := add_pos_of_nonneg_of_pos hx (section14GuideEdge_pos P δ hδ hg)
  have hInt : Integrable w μ := section14ExposedGapLaw_reciprocal_integrable P x a b δ hδ hg hD n
  have hAe : ∀ᵐ y ∂μ, 0 < w y := by
    filter_upwards [section14ExposedGapLaw_support P a b δ hδ hg] with y hy
    have hp : 0 < x+y := by linarith only [hD,hy]
    exact pow_pos (inv_pos.mpr hp) n
  have hS : Function.support w =ᵐ[μ] univ := by
    filter_upwards [hAe] with y hy
    simp [Function.mem_support,hy.ne']
  apply (integral_pos_iff_support_of_nonneg_ae (hAe.mono (fun _ h => h.le)) hInt).2
  rw [measure_congr hS]
  exact section14ExposedGapLaw_univ_pos P a b δ ha hb hδ hg

theorem section14ActualFspec_pos (P : Support ℝ) (M x a b δ : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) : 0 < section14ActualFspec P M x a b := by
  rw [section14ActualFspec_as_same_exposure P M x a b δ hx ha.le hb.le hδ hg]
  exact mul_pos (by positivity) (section14ExposedGapLaw_moment_pos P x a b δ 1 hx ha hb hδ hg)

theorem section14ActualFspec_strict_slope (P : Support ℝ) (M x a b δ : ℝ)
    (hM : 0 < M) (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    deriv (fun z => section14ActualFspec P M z a b) x < 0 := by
  rw [(section14ActualFspec_hasDeriv P M x a b δ hx ha.le hb.le hδ hg).deriv]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity))
    (section14ExposedGapLaw_moment_pos P x a b δ 2 hx.le ha hb hδ hg)

#print axioms section14ExposedGapLaw_univ_pos
#print axioms section14ExposedGapLaw_moment_pos
#print axioms section14ActualFspec_pos
#print axioms section14ActualFspec_strict_slope
end SAQG.Quantum
