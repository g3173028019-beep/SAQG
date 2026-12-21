import Dynamics.Section16ComplianceSlope
import Dynamics.Section16PoleSlope
import Dynamics.Section16RigidSlope
import Dynamics.OrderComplianceCalibration
import Dynamics.ComplianceVisibleSpread

/-! The comparison Fᵣ′<F′<0 in source pole:slopes. The rigid reference
is the port-matched basal y₀, *not* the later §20 rigid body matched
to the full measured static readout. Strictness comes from actual
nonzero guide spectral mass above its basal edge. -/
namespace SAQG.Full.Dynamics.Section16CompSlopeStrict
open Set Filter MeasureTheory SAQG.Quantum
open Section16Reciprocal Section16IntegratedOrder Section16ComplianceSlope Section16RigidSlope
open scoped Interval ENNReal
noncomputable section
set_option maxHeartbeats 1600000

private theorem integral_pos_ae_strict {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (hμ : μ≠0) {f : E→ℝ} (hf : Integrable f μ) (h : ∀ᵐ z ∂μ, 0<f z) : 0<∫ z, f z ∂μ := by
  have H : Function.support f=ᵐ[μ] univ := h.mono (fun z hz=>by simp [Function.mem_support,hz.ne'])
  exact (integral_pos_iff_support_of_nonneg_ae (h.mono (fun _ hz=>hz.le)) hf).2
    (by rw [measure_congr H]; exact Measure.measure_univ_pos.2 hμ)

private def sample (x y : ℝ) (r : ℝ×ℝ) : ℝ := ((x+y+r.1+r.2)⁻¹)^2
private def avg (x a b y : ℝ) : ℝ := ∫ r, sample x y r ∂exposureMeasure a b

private theorem sample_i (x a b y : ℝ) (hy : 0<x+y) :
    Integrable (sample x y) (exposureMeasure a b) := by
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  refine (integrable_const (((x+y)⁻¹)^2 : ℝ)).mono'
    ((show Measurable (sample x y) by unfold sample; fun_prop).aestronglyMeasurable) ?_
  filter_upwards [exposure_support_inner a b] with r hr
  have hP : x+y≤x+y+r.1+r.2 := by linarith [hr.1.1,hr.2.1]
  rw [sample,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (hy.le.trans hP)) (inv_anti₀ hy hP) 2

private theorem avg_pos (x a b y : ℝ) (hy : 0<x+y) (ha : 0<a) (hb : 0<b) :
    0<avg x a b y := by
  apply integral_pos_ae_strict (physicalExposureMeasure_ne_zero a b ha hb) (sample_i x a b y hy)
  filter_upwards [exposure_support_inner a b] with r hr
  have h : 0<x+y+r.1+r.2 := by linarith [hr.1.1,hr.2.1]
  exact pow_pos (inv_pos.2 h) 2

private theorem avg_strict (x a b y z : ℝ) (hy : 0<x+y) (hz : y<z)
    (ha : 0<a) (hb : 0<b) : avg x a b z<avg x a b y := by
  have hZ : 0<x+z := by linarith
  have HA := sample_i x a b y hy
  have HB := sample_i x a b z hZ
  have h := integral_pos_ae_strict (physicalExposureMeasure_ne_zero a b ha hb) (HA.sub HB) (by
    filter_upwards [exposure_support_inner a b] with r hr
    have hp : 0<x+y+r.1+r.2 := by linarith [hr.1.1,hr.2.1]
    have hq : x+y+r.1+r.2<x+z+r.1+r.2 := by linarith
    have hInv := inv_strictAnti₀ hp hq
    exact sub_pos.2 (pow_lt_pow_left₀ hInv (inv_nonneg.2 (hp.trans hq).le) (by decide)))
  change 0 < ∫ r, sample x y r-sample x z r ∂exposureMeasure a b at h
  rw [integral_sub HA HB] at h
  exact sub_pos.1 h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem guide_base_eq_inverse (S : SpectralPort ι) :
    guideF S.dynamics 0=inversePort S 0 := by
  rw [guideF_matches _ _ le_rfl,inversePort_literal S 0 le_rfl,S.dynamics_T]

omit [DecidableEq ι] in
private theorem avg_at_base_eq_g (S : SpectralPort ι) (δ x a b : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (hx : 0≤x) (ha : 0<a) (hb : 0<b) :
    avg x a b (inversePort S 0)=g a b (x+inversePort S 0) := by
  let y₀ := inversePort S 0
  have hY : 0<x+y₀ := add_pos_of_nonneg_of_pos hx (inv_pos.2 (moment_one_pos S 0 le_rfl))
  unfold avg exposureMeasure
  rw [integral_prod _ (sample_i x a b y₀ hY)]
  simp_rw [← intervalIntegral.integral_of_le ha.le,← intervalIntegral.integral_of_le hb.le]
  rw [← staticDensity_eq_literal_g S x a b 0 hx ha.le hb.le le_rfl,
    ← pointwise_calibration S.dynamics x a b 0 δ hb.le ha.le hx le_rfl hd (S.dynamics_gap δ hg)]
  apply intervalIntegral.integral_congr
  intro u hu
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le ha.le] at hu
  rw [uIcc_of_le hb.le] at hv
  have hYeq : (portResponse S.dynamics 0)⁻¹=y₀ :=
    (guideF_matches S.dynamics 0 le_rfl).symm.trans (guide_base_eq_inverse S)
  change sample x y₀ (u,v) = compressedPort S.dynamics (x+u+v) 0 ^ 2
  rw [compressedPort_inv _ _ _ (by linarith [hu.1,hv.1]) le_rfl,hYeq]
  unfold sample
  ring_nf

private theorem average_guide_moment_less_than_basal (S : SpectralPort ι) (δ x a b : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (hs : baseVisibleSpread S) :
    0 < inverseGuideMoment (complianceGuide S δ a b hd hg) 2 x ∧
      inverseGuideMoment (complianceGuide S δ a b hd hg) 2 x < g a b (x+inversePort S 0) := by
  let y₀ := inversePort S 0
  let ν := (guideCDF S.dynamics δ hd (S.dynamics_gap δ hg)).measure
  let μ := exposureMeasure a b
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  let _ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hy₀ : 0<y₀ := inv_pos.2 (moment_one_pos S 0 le_rfl)
  have hY₀ : 0<x+y₀ := by positivity
  have hy : ∀ᵐ y ∂ν, y₀≤y := by
    change ∀ᵐ y ∂ν, inversePort S 0≤y
    rw [← guide_base_eq_inverse S,ae_iff]
    simp only [not_le]
    exact guide_measure_open_below S.dynamics δ hd (S.dynamics_gap δ hg)
  have hPos : ∀ᵐ y ∂ν, 0<avg x a b y := hy.mono (fun y hh=>avg_pos x a b y (by linarith) ha hb)
  have hLe : ∀ᵐ y ∂ν, avg x a b y≤avg x a b y₀ := hy.mono (fun y hh=>by
    rcases hh.eq_or_lt with e|h
    · rw [e]
    · exact (avg_strict x a b y₀ y hY₀ h ha hb).le)
  have hf : Measurable (fun p : ℝ×(ℝ×ℝ)=>sample x p.1 p.2) := by unfold sample; fun_prop
  have hM : Measurable (avg x a b) := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hI : Integrable (avg x a b) ν :=
    (integrable_const (avg x a b y₀)).mono' hM.aestronglyMeasurable (by
      filter_upwards [hPos,hLe] with y hp hl
      simpa only [Real.norm_of_nonneg hp.le] using hl)
  have hD : Integrable (fun y=> avg x a b y₀-avg x a b y) ν :=
    (integrable_const _).sub hI
  have hMass := ComplianceCone.visible_guide_measure_not_single_atom S.dynamics δ hd
    (S.dynamics_gap δ hg) (measuredSpread_implies_visible_levels S hs)
  rw [guide_base_eq_inverse S] at hMass
  have hN : 0<ν (Function.support (fun y=>avg x a b y₀-avg x a b y)) := by
    have H : {y | y≠y₀} ≤ᵐ[ν] Function.support (fun y=>avg x a b y₀-avg x a b y) := by
      filter_upwards [hy] with y hi hn
      exact (sub_pos.2 (avg_strict x a b y₀ y hY₀ (lt_of_le_of_ne hi (Ne.symm hn)) ha hb)).ne'
    exact (pos_iff_ne_zero.2 hMass).trans_le (measure_mono_ae H)
  have hStrict := (integral_pos_iff_support_of_nonneg_ae (hLe.mono (fun _ h=>sub_nonneg.2 h)) hD).2 hN
  rw [integral_sub (integrable_const _) hI,integral_const,probReal_univ,one_smul] at hStrict
  have hPI : Integrable (fun q : ℝ×(ℝ×ℝ)=>sample x q.1 q.2) (ν.prod μ) := by
    refine (integrable_const (((x+y₀)⁻¹)^2 : ℝ)).mono' hf.aestronglyMeasurable ?_
    have H₁ := (Measure.quasiMeasurePreserving_fst (μ:=ν) (ν:=μ)).ae hy
    have H₂ := (Measure.quasiMeasurePreserving_snd (μ:=ν) (ν:=μ)).ae (exposure_support_inner a b)
    filter_upwards [H₁.and H₂] with q hq
    have hP : x+y₀≤x+q.1+q.2.1+q.2.2 := by linarith [hq.1,hq.2.1.1,hq.2.2.1]
    rw [sample,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hY₀.le.trans hP)) (inv_anti₀ hY₀ hP) 2
  have hEq : inverseGuideMoment (complianceGuide S δ a b hd hg) 2 x =
      ∫ y, avg x a b y ∂ν := by
    let p := fun r : (ℝ×ℝ)×ℝ=>r.1.1+r.1.2+r.2
    have hPM : Measurable p := by unfold p; fun_prop
    change (∫ z, ((x+z)⁻¹)^2 ∂(μ.prod ν).map p)=_
    rw [integral_map hPM.aemeasurable (by fun_prop)]
    calc
      _ = ∫ q : ℝ×(ℝ×ℝ), ((x+p q.swap)⁻¹)^2 ∂ν.prod μ :=
        (integral_prod_swap (μ:=μ) (ν:=ν) (fun q=>((x+p q)⁻¹)^2)).symm
      _ = ∫ q : ℝ×(ℝ×ℝ), sample x q.1 q.2 ∂ν.prod μ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun ⟨z,⟨r₁,r₂⟩⟩=>by unfold sample p; dsimp; ring_nf)
      _ = _ := integral_prod _ hPI
  rw [hEq,← avg_at_base_eq_g S δ x a b hd hg hx ha hb]
  exact ⟨integral_pos_ae_strict (Measure.measure_univ_pos.1 (by rw [measure_univ]; exact one_pos)) hI hPos,sub_pos.1 hStrict⟩

theorem source_rigid_stricter_negative_slope (S : SpectralPort ι) (M δ x a b : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hM : 0<M)
    (hs : baseVisibleSpread S) :
    let C := M/(32*Real.pi^2)
    deriv (rigidReference a b C (inversePort S 0)) x <
      deriv (physicalCompF S M δ a b hd hg) x ∧ deriv (physicalCompF S M δ a b hd hg) x<0 := by
  intro C
  have hy : 0<x+inversePort S 0 := add_pos_of_nonneg_of_pos hx (inv_pos.2 (moment_one_pos S 0 le_rfl))
  have hC : 0<C := by unfold C; positivity
  rw [(rigidReference_first a b C (inversePort S 0) x ha hb hy).deriv,
    (physical_comp_first S M δ x a b hd hg (by linarith)).deriv]
  have H := average_guide_moment_less_than_basal S δ x a b hd hg hx ha hb hs
  change -C*g a b (x+inversePort S 0) < -C*inverseGuideMoment (complianceGuide S δ a b hd hg) 2 x
    ∧ -C*inverseGuideMoment (complianceGuide S δ a b hd hg) 2 x<0
  exact ⟨mul_lt_mul_of_neg_left H.2 (neg_neg_of_pos hC),mul_neg_of_neg_of_pos (neg_neg_of_pos hC) H.1⟩

/-- K=zR: the quadratic coefficient is 2γ, and the cubic is H₆. -/
def readoutGamma (R : ℝ→ℝ) : ℝ := deriv R 0/2
def readoutH6 (R : ℝ→ℝ) : ℝ := deriv (deriv R) 0/2

theorem exact_source_slope_table (S : SpectralPort ι) (M δ x a b : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (hM : 0<M) (hs : baseVisibleSpread S) :
    let C := M/(32*Real.pi^2)
    let Fr := rigidReference a b C (inversePort S 0)
    let F := physicalCompF S M δ a b hd hg
    let P := Section16PoleSlope.collectiveResponse S M x a b
    let N := complianceResponse S M δ x a b hd hg
    let f₁ := moment S 2 0/(moment S 1 0)^2
    (12*readoutGamma P=deriv Fr x ∧ 60*readoutH6 P=f₁*deriv (deriv Fr) x) ∧
      (12*readoutGamma N=deriv F x ∧ 60*readoutH6 N=deriv (deriv F) x) ∧
      deriv Fr x<deriv F x ∧ deriv F x<0 := by
  intro C Fr F P N f₁
  have hp := Section16PoleSlope.original_collective_first_two_response_derivatives
    S M x a b δ hx ha hb hd hg
  have hn := original_compliance_first_two_response_derivatives S M δ x a b hd hg hx
  change HasDerivAt P (deriv Fr x/6) 0 ∧
    HasDerivAt (deriv P) (f₁*deriv (deriv Fr) x/30) 0 at hp
  change HasDerivAt N (deriv F x/6) 0 ∧ HasDerivAt (deriv N) (deriv (deriv F) x/30) 0 at hn
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,source_rigid_stricter_negative_slope S M δ x a b hd hg hx ha hb hM hs⟩
  · rw [readoutGamma,hp.1.deriv]
    ring
  · rw [readoutH6,hp.2.deriv]
    ring
  · rw [readoutGamma,hn.1.deriv]
    ring
  · rw [readoutH6,hn.2.deriv]
    ring

#print axioms source_rigid_stricter_negative_slope
#print axioms exact_source_slope_table
end
end SAQG.Full.Dynamics.Section16CompSlopeStrict
