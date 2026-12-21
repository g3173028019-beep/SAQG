import Dynamics.Section16RampIdentity
import Dynamics.Section16LaplaceCompact
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The signed four-corner spectral ramp is itself the physical positive
gap measure. Indeed its two Jordan pieces and the positive exposure law
are compactly supported finite measures with the same known heat probes. -/
namespace SAQG.Full.Dynamics.Section16RampMeasure
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum
open SAQG.Full.Dynamics.Section16RampIdentity SAQG.Full.Dynamics.Section16LaplaceCompact
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1100000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def upperGap (S : SpectralPort ι) (B : ℝ) := (∑ i, S.mass i^2)+B

theorem axialGapMeasure_upper (S : SpectralPort ι) (x a b : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) :
    ∀ᵐ y ∂axialGapMeasure S x a b, y≤upperGap S (x+a+b) := by
  let B := max 0 (x+a+b)
  let U := upperGap S (x+a+b)
  have hB : B=x+a+b := max_eq_right (by positivity)
  unfold axialGapMeasure
  rw [Measure.ae_comp_iff (measurableSet_Iic : MeasurableSet (Iic U))]
  filter_upwards with r
  unfold axialExposureGapKernel
  rw [Kernel.comap_apply]
  let c := clippedLoad x B (le_max_left _ _) r
  change ∀ᵐ s ∂axialGapKernel S B c, s≤U
  have hL : ∀ᵐ y ∂loadedLevelLaw S B c, y≤U := by
    unfold loadedLevelLaw
    rw [ae_finsetSum_measure_iff]
    intro i _
    have hbB : B≤x+a+b := le_of_eq hB
    have hcB : (c : ℝ)≤x+a+b := c.property.2.trans hbB
    have h := actual_exposure_ceiling S c.property.1 hcB i
    have hD : ∀ᵐ y ∂Measure.dirac ((loadedPort S c.val c.property.1).mass i), y≤U :=
      (ae_dirac_iff (measurableSet_Iic : MeasurableSet (Iic U))).2 h
    exact ((Measure.AbsolutelyContinuous.rfl : Measure.dirac _ ≪ Measure.dirac _).smul_left _).ae_le hD
  let _ : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance
  unfold axialGapKernel pairSamplingKernel
  rw [Kernel.map_apply _ massSquaredMix_measurable,
    ae_map_iff massSquaredMix_measurable.aemeasurable (measurableSet_Iic : MeasurableSet (Iic U)),
    Kernel.prod_apply,Kernel.prod_apply,Kernel.const_apply]
  let _ : IsProbabilityMeasure (loadedLevelLaw S B c) := loadedLevelLaw_probability S B c
  have hh : ∀ᵐ ij ∂(loadedLevelLaw S B c).prod (loadedLevelLaw S B c), ij.1≤U ∧ ij.2≤U := by
    refine (Measure.ae_prod_iff_ae_ae ((measurableSet_Iic : MeasurableSet (Iic U)).prod measurableSet_Iic)).2 ?_
    filter_upwards [hL] with i hi
    filter_upwards [hL] with j hj
    exact ⟨hi,hj⟩
  refine (Measure.ae_prod_iff_ae_ae (massSquaredMix_measurable measurableSet_Iic)).2 ?_
  filter_upwards [hh] with ij hij
  filter_upwards [parameter_ae] with u hu
  have H1 := mul_nonneg (sub_nonneg.mpr hu.2.le) (sub_nonneg.mpr hij.1)
  have H2 := mul_nonneg hu.1.le (sub_nonneg.mpr hij.2)
  change (1-u)*ij.1+u*ij.2≤U
  nlinarith

def rampPart (d U : ℝ) (r : ℝ→ℝ) : Measure ℝ :=
  (volume.restrict (Icc d U)).withDensity (fun y=>ENNReal.ofReal (r y))

theorem rampPart_finite (d U : ℝ) {r : ℝ→ℝ} (hr : Continuous r) :
    IsFiniteMeasure (rampPart d U r) := by
  let ρ : Measure ℝ := volume.restrict (Icc d U)
  have : IsFiniteMeasure ρ := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hr.continuousOn
  refine ⟨?_⟩
  change (ρ.withDensity (fun y=>ENNReal.ofReal (r y))) univ<∞
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h : (∫⁻ y, ENNReal.ofReal (r y) ∂ρ)≤∫⁻ _y : ℝ, ENNReal.ofReal C ∂ρ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc d U))]
      with y hy
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC y hy))
  exact h.trans_lt (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

theorem rampPart_support (d U : ℝ) (r : ℝ→ℝ) :
    ∀ᵐ y ∂rampPart d U r, y∈Icc d U :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

theorem rampPart_sub_integrals (d U : ℝ) {r f : ℝ→ℝ} (hr : Continuous r) (hf : Continuous f) :
    (∫ y, f y ∂rampPart d U r) - (∫ y, f y ∂rampPart d U (fun y=>-r y)) =
      ∫ y in Icc d U, r y*f y := by
  unfold rampPart
  have hR : Measurable (fun y=>ENNReal.ofReal (r y)) := ENNReal.measurable_ofReal.comp hr.measurable
  have hN : Measurable (fun y=>ENNReal.ofReal (-r y)) := ENNReal.measurable_ofReal.comp hr.neg.measurable
  rw [integral_withDensity_eq_integral_toReal_smul hR (by filter_upwards with y; exact ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hN (by filter_upwards with y; exact ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal',smul_eq_mul]
  have hP : Continuous (fun y=>max (r y) 0*f y) := (hr.max continuous_const).mul hf
  have hN' : Continuous (fun y=>max (-r y) 0*f y) := (hr.neg.max continuous_const).mul hf
  rw [← integral_sub (hP.continuousOn.integrableOn_compact isCompact_Icc)
    (hN'.continuousOn.integrableOn_compact isCompact_Icc)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  change max (r y) 0*f y-max (-r y) 0*f y=r y*f y
  by_cases h : 0≤r y
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · have h' := le_of_not_ge h
    rw [max_eq_right h',max_eq_left (neg_nonneg.mpr h')]
    ring

theorem actual_positive_ramp_measure (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0≤δ) (hg : ∀ i, δ≤S.mass i^2) :
    let U := upperGap S (x+a+b)
    let r := traceRampRectangle S x a b hx ha hb
    axialGapMeasure S x a b + rampPart δ U (fun y=>-r y) = rampPart δ U r := by
  intro U r
  let μ := axialGapMeasure S x a b
  let μ₁ := μ+rampPart δ U (fun y=>-r y)
  let μ₂ := rampPart δ U r
  have hr : Continuous r := traceRampRectangle_continuous S x a b hx ha hb
  have hF1 : IsFiniteMeasure (rampPart δ U (fun y=>-r y)) := rampPart_finite δ U hr.neg
  have hF2 : IsFiniteMeasure μ₂ := rampPart_finite δ U hr
  have hFμ : IsFiniteMeasure μ := axialGapMeasure_finite S x a b
  have hF : IsFiniteMeasure μ₁ := by dsimp [μ₁]; infer_instance
  have hμ : ∀ᵐ y ∂μ, y∈Icc δ U := (axialGapMeasure_gap S x a b δ hg).and
    (axialGapMeasure_upper S x a b hx ha hb)
  have h1 : ∀ᵐ y ∂μ₁, y∈Icc δ U := ae_add_measure_iff.2 ⟨hμ,rampPart_support _ _ _⟩
  have h2 : ∀ᵐ y ∂μ₂, y∈Icc δ U := rampPart_support _ _ _
  have hE (n : ℕ) : (∫ y, Real.exp (-((n:ℝ)+1)*y) ∂μ₁) =
      ∫ y, Real.exp (-((n:ℝ)+1)*y) ∂μ₂ := by
    let t := (n:ℝ)+1
    have ht : 0<t := by unfold t; positivity
    let f : ℝ→ℝ := fun y=>Real.exp (-t*y)
    have hf : Continuous f := Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hI : Integrable f μ := axialHeat_integrable_atom S x a b δ t ht.le hg
    have hJ : Integrable f (rampPart δ U (fun y=>-r y)) := by
      rw [show rampPart δ U (fun y=>-r y)=
        (volume.restrict (Icc δ U)).withDensity (fun y=>ENNReal.ofReal (-r y)) from rfl]
      apply (integrable_withDensity_iff_integrable_smul'
        (ENNReal.measurable_ofReal.comp hr.neg.measurable)
        (by filter_upwards with y; exact ENNReal.ofReal_lt_top)).2
      change IntegrableOn (fun y=>(ENNReal.ofReal (-r y)).toReal*f y) (Icc δ U)
      simp only [ENNReal.toReal_ofReal']
      exact ((hr.neg.max continuous_const).mul hf).continuousOn.integrableOn_compact isCompact_Icc
    change (∫ y, f y ∂μ₁)=∫ y, f y ∂μ₂
    unfold μ₁
    rw [integral_add_measure hI hJ]
    have H := rampPart_sub_integrals δ U hr hf
    have hHeat := axial_ramp_matches_positive_heat S x a b δ t hx ha hb ht hg
    change (∫ y in Icc δ U, r y*f y) = ∫ y, f y ∂μ at hHeat
    change (∫ y, f y ∂μ₂)-(∫ y, f y ∂rampPart δ U (fun y=>-r y)) = _ at H
    linarith [H.trans hHeat]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact continuous_probes_of_positive_laplace μ₁ μ₂ hd h1 h2 hE f f.continuous

theorem actual_gap_measure_is_ramp (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0≤δ) (hg : ∀ i, δ≤S.mass i^2) :
    let U := upperGap S (x+a+b)
    let r := traceRampRectangle S x a b hx ha hb
    axialGapMeasure S x a b = rampPart δ U r ∧
      ∀ᵐ y : ℝ ∂volume.restrict (Icc δ U), 0≤r y := by
  intro U r
  let P := rampPart δ U r
  let N := rampPart δ U (fun y=>-r y)
  let A : Set ℝ := {y | r y<0}
  have hr : Continuous r := traceRampRectangle_continuous S x a b hx ha hb
  have hA : MeasurableSet A := measurableSet_lt hr.measurable measurable_const
  have H : axialGapMeasure S x a b + N = P :=
    actual_positive_ramp_measure S x a b δ hx ha hb hd hg
  have hR : Measurable (fun y=>ENNReal.ofReal (r y)) := ENNReal.measurable_ofReal.comp hr.measurable
  have hN : Measurable (fun y=>ENNReal.ofReal (-r y)) := ENNReal.measurable_ofReal.comp hr.neg.measurable
  have hP0 : P A=0 := by
    unfold P rampPart
    rw [withDensity_apply _ hA,lintegral_eq_zero_iff hR]
    filter_upwards [ae_restrict_mem hA (μ:=volume.restrict (Icc δ U))] with y hy
    exact ENNReal.ofReal_eq_zero.mpr (show r y<0 from hy).le
  have hNoff : N Aᶜ=0 := by
    unfold N rampPart
    rw [withDensity_apply _ hA.compl,lintegral_eq_zero_iff hN]
    filter_upwards [ae_restrict_mem hA.compl (μ:=volume.restrict (Icc δ U))] with y hy
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (le_of_not_gt hy))
  have hNon : N A=0 := by
    have J := congrArg (fun m : Measure ℝ=>m A) H
    change axialGapMeasure S x a b A + N A=P A at J
    rw [hP0] at J
    exact (add_eq_zero.mp J).2
  have hN0 : N=0 := Measure.measure_univ_eq_zero.mp (by
    rw [← measure_add_measure_compl hA,hNon,hNoff,add_zero])
  refine ⟨by rw [hN0,add_zero] at H; exact H,?_⟩
  have Z := congrArg (fun m : Measure ℝ=>m univ) hN0
  change ((volume.restrict (Icc δ U)).withDensity (fun y=>ENNReal.ofReal (-r y))) univ=0 at Z
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_eq_zero_iff hN] at Z
  exact Z.mono (fun y hy=>neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hy))

#print axioms axialGapMeasure_upper
#print axioms actual_positive_ramp_measure
#print axioms actual_gap_measure_is_ramp
end
end SAQG.Full.Dynamics.Section16RampMeasure
