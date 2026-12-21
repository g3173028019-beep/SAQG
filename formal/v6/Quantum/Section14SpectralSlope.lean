import Dynamics.GuideAbsoluteTest

/-! §14 lines 4251–4258. The exposed squared-gap law is the actual
station rectangle times the same §6 guide CDF measure gapped below,
pushed forward by y+u+v. Differentiation is in the shared squared
load x, with the support and the rectangle fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace SAQG.Quantum
open SAQG.Full.Dynamics

noncomputable def section14ExposureBase (P : Support ℝ) (a b δ : ℝ) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) : Measure ((ℝ×ℝ)×ℝ) :=
  (exposureMeasure a b).prod (guideCDF P δ hδ hg).measure

def section14ExposedShift (q : (ℝ×ℝ)×ℝ) : ℝ := q.1.1+q.1.2+q.2

noncomputable def section14ExposedGapLaw (P : Support ℝ) (a b δ : ℝ) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) : Measure ℝ :=
  Measure.map section14ExposedShift (section14ExposureBase P a b δ hδ hg)

instance section14ExposureBase_finite (P : Support ℝ) (a b δ : ℝ) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) : IsFiniteMeasure (section14ExposureBase P a b δ hδ hg) := by
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  let _ : IsProbabilityMeasure (guideCDF P δ hδ hg).measure := ⟨guide_measure_unit P δ hδ hg⟩
  unfold section14ExposureBase
  infer_instance

instance section14ExposedGapLaw_finite (P : Support ℝ) (a b δ : ℝ) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) : IsFiniteMeasure (section14ExposedGapLaw P a b δ hδ hg) := by
  unfold section14ExposedGapLaw
  infer_instance

theorem section14ExposedShift_measurable : Measurable section14ExposedShift := by
  unfold section14ExposedShift
  fun_prop

theorem section14GuideEdge_pos (P : Support ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) : 0 < guideF P 0 := by
  have h := (compressedPort_bound P 0 0 δ (by norm_num) (by norm_num) hδ hg).1
  rw [guideF_matches P 0 (by norm_num)]
  exact inv_pos.mpr (by simpa only [compressedPort,zero_mul,add_zero,div_one] using h)

theorem section14ExposureBase_support (P : Support ℝ) (a b δ : ℝ) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    ∀ᵐ q ∂section14ExposureBase P a b δ hδ hg, guideF P 0 ≤ section14ExposedShift q := by
  let ν := (guideCDF P δ hδ hg).measure
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit P δ hδ hg⟩
  have hν : ∀ᵐ y ∂ν, guideF P 0 ≤ y := by
    rw [ae_iff]
    simp only [not_le]
    exact guide_measure_open_below P δ hδ hg
  change ∀ᵐ q ∂(exposureMeasure a b).prod ν, guideF P 0 ≤ section14ExposedShift q
  apply (Measure.ae_prod_iff_ae_ae
    (show MeasurableSet {q | guideF P 0 ≤ section14ExposedShift q} from
      measurableSet_le measurable_const section14ExposedShift_measurable)).2
  filter_upwards [exposure_support_inner a b] with r hr
  filter_upwards [hν] with y hy
  change guideF P 0 ≤ r.1+r.2+y
  linarith only [hy,hr.1.1,hr.2.1]

theorem section14ExposedGapLaw_support (P : Support ℝ) (a b δ : ℝ) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    ∀ᵐ y ∂section14ExposedGapLaw P a b δ hδ hg, guideF P 0 ≤ y := by
  unfold section14ExposedGapLaw
  rw [ae_map_iff section14ExposedShift_measurable.aemeasurable measurableSet_Ici]
  exact section14ExposureBase_support P a b δ hδ hg

theorem section14ExposedGapLaw_reciprocal_integrable (P : Support ℝ)
    (x a b δ : ℝ) (hδ : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2)
    (hx : 0 < x+guideF P 0) (n : ℕ) :
    Integrable (fun y => ((x+y)⁻¹)^n) (section14ExposedGapLaw P a b δ hδ hg) := by
  refine (integrable_const (((x+guideF P 0)⁻¹)^n : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [section14ExposedGapLaw_support P a b δ hδ hg] with y hy
  have hn : 0 < x+y := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hn.le) _)]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hn.le) (inv_anti₀ hx (by linarith)) n

noncomputable def section14ActualFspec (P : Support ℝ) (M x a b : ℝ) : ℝ :=
  M/(4*Real.pi)*guideWorkJ P x a b

theorem section14ActualFspec_as_same_exposure (P : Support ℝ) (M x a b δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    section14ActualFspec P M x a b =
      M/(32*Real.pi^2)*inverseGuideMoment (section14ExposedGapLaw P a b δ hδ hg) 1 x := by
  let ν := (guideCDF P δ hδ hg).measure
  let μ := section14ExposedGapLaw P a b δ hδ hg
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit P δ hδ hg⟩
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  have hReg : 0 < x+guideF P 0 := add_pos_of_nonneg_of_pos hx (section14GuideEdge_pos P δ hδ hg)
  have hInt : Integrable (fun q : (ℝ×ℝ)×ℝ => (x+section14ExposedShift q)⁻¹)
      ((exposureMeasure a b).prod ν) := by
    have h := section14ExposedGapLaw_reciprocal_integrable P x a b δ hδ hg hReg 1
    simp only [pow_one] at h
    exact (integrable_map_measure (by fun_prop) section14ExposedShift_measurable.aemeasurable).1 h
  have hId : inverseGuideMoment μ 1 x = 8*Real.pi*guideWorkJ P x a b := by
    rw [static_guide_full_stieltjes P x a b δ hx ha hb hδ hg]
    unfold inverseGuideMoment μ section14ExposedGapLaw
    simp only [pow_one]
    rw [integral_map section14ExposedShift_measurable.aemeasurable (by fun_prop)]
    change (∫ q : (ℝ×ℝ)×ℝ, (x+section14ExposedShift q)⁻¹ ∂(exposureMeasure a b).prod ν) = _
    rw [integral_prod _ hInt]
    apply integral_congr_ae
    filter_upwards with r
    apply integral_congr_ae
    filter_upwards with y
    unfold section14ExposedShift
    ring_nf
  change M/(4*Real.pi)*guideWorkJ P x a b = M/(32*Real.pi^2)*inverseGuideMoment μ 1 x
  rw [hId]
  field_simp [Real.pi_ne_zero] <;> ring

theorem section14ActualFspec_hasDeriv (P : Support ℝ) (M x a b δ : ℝ)
    (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    HasDerivAt (fun z => section14ActualFspec P M z a b)
      (-(M/(32*Real.pi^2))*inverseGuideMoment (section14ExposedGapLaw P a b δ hδ hg) 2 x) x := by
  let μ := section14ExposedGapLaw P a b δ hδ hg
  have hReg : -guideF P 0 < x := by linarith [section14GuideEdge_pos P δ hδ hg]
  have h := (inverseGuideMoment_derivative μ 1 (guideF P 0) x
    (section14ExposedGapLaw_support P a b δ hδ hg) hReg).const_mul (M/(32*Real.pi^2))
  have hD : HasDerivAt (fun z => (M/(32*Real.pi^2))*inverseGuideMoment μ 1 z)
      (-(M/(32*Real.pi^2))*inverseGuideMoment μ 2 x) x := by simpa using h
  apply hD.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with z hz
  exact section14ActualFspec_as_same_exposure P M z a b δ (le_of_lt hz) ha hb hδ hg

noncomputable def section14CouplingAtMass (a b L s : ℝ) : ℝ :=
  Real.sqrt (a*b)*L/(2*Real.sqrt s)

theorem section14CouplingAtMass_sq (a b L s : ℝ) (hab : 0 ≤ a*b) (hs : 0 < s) :
    section14CouplingAtMass a b L s^2 = a*b*L^2/(4*s) := by
  unfold section14CouplingAtMass
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hab,Real.sq_sqrt hs.le]
  norm_num

theorem section14ActualFspec_weighted_coupling (P : Support ℝ) (M x a b L δ : ℝ)
    (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) (hF : 0 < section14ActualFspec P M x a b) :
    let μ := section14ExposedGapLaw P a b δ hδ hg
    (∫ y, (x+y)⁻¹ * (section14CouplingAtMass a b L (x+y))^2 ∂μ)/
        inverseGuideMoment μ 1 x =
      -a*b*L^2 * deriv (fun z => section14ActualFspec P M z a b) x /
        (4*section14ActualFspec P M x a b) := by
  let μ := section14ExposedGapLaw P a b δ hδ hg
  let W := inverseGuideMoment μ 1 x
  let W₂ := inverseGuideMoment μ 2 x
  let k := M/(32*Real.pi^2)
  have hV : section14ActualFspec P M x a b = k*W :=
    section14ActualFspec_as_same_exposure P M x a b δ hx.le ha hb hδ hg
  have hD : deriv (fun z => section14ActualFspec P M z a b) x = -k*W₂ :=
    (section14ActualFspec_hasDeriv P M x a b δ hx ha hb hδ hg).deriv
  have hInt : (∫ y, (x+y)⁻¹ * (section14CouplingAtMass a b L (x+y))^2 ∂μ) =
      (a*b*L^2/4)*W₂ := by
    unfold W₂ inverseGuideMoment
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [section14ExposedGapLaw_support P a b δ hδ hg] with y hy
    have hp : 0 < x+y := by linarith [section14GuideEdge_pos P δ hδ hg]
    rw [section14CouplingAtMass_sq a b L (x+y) (mul_nonneg ha hb) hp]
    field_simp [hp.ne'] <;> ring
  change _ / W = _
  rw [hInt,hD,hV]
  have hk : k ≠ 0 := by
    intro hh
    rw [hV,hh,zero_mul] at hF
    exact (lt_irrefl _) hF
  have hW : W ≠ 0 := by
    intro hh
    rw [hV,hh,mul_zero] at hF
    exact (lt_irrefl _) hF
  field_simp [hk,hW] <;> ring

#print axioms section14ActualFspec_as_same_exposure
#print axioms section14ActualFspec_hasDeriv
#print axioms section14ActualFspec_weighted_coupling
end SAQG.Quantum
