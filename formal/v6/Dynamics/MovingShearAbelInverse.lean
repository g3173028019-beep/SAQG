import Dynamics.MovingShearArcsine
import Mathlib.MeasureTheory.Integral.Prod

/-! §30 Eq. (pw:invert). Two actual real Abel integrals compose to
π times the primitive, with Tonelli and an explicit integrable
nonnegative kernel, not a formal exchange of singular integrals. -/
namespace SAQG.Full.Dynamics.MovingShearAbelInverse
open SAQG.Full.Dynamics.MovingShearArcsine
open MeasureTheory Set Filter
open scoped ENNReal Interval Topology
noncomputable section
set_option maxHeartbeats 1200000

def halfAbel (A : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1/2)*∫ t in Ioo (0:ℝ) u, A t/Real.sqrt (u-t)

def abel (R : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ u in Ioo (0:ℝ) h, R u/Real.sqrt (h-u)

private def triangleKernel (A : ℝ → ℝ) (h : ℝ) (p : ℝ×ℝ) : ℝ :=
  if p.2 < p.1 then A p.2*arcade p.2 h p.1 else 0

private theorem triangle_measurable (A : ℝ → ℝ) (h : ℝ) (hA : Measurable A) :
    Measurable (triangleKernel A h) := by
  unfold triangleKernel arcade
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop) measurable_const

private theorem upper_restrict (h t : ℝ) (ht : t ∈ Ioo (0:ℝ) h) :
    (volume.restrict (Ioo (0:ℝ) h)).restrict (Ioi t) = volume.restrict (Ioo t h) := by
  rw [Measure.restrict_restrict measurableSet_Ioi]
  congr 1
  ext u
  constructor
  · rintro ⟨hu,hu'⟩
    exact ⟨hu,hu'.2⟩
  · intro hu
    exact ⟨hu.1,⟨ht.1.trans hu.1,hu.2⟩⟩

private theorem lower_restrict (h u : ℝ) (hu : u ∈ Ioo (0:ℝ) h) :
    (volume.restrict (Ioo (0:ℝ) h)).restrict (Iio u) = volume.restrict (Ioo 0 u) := by
  rw [Measure.restrict_restrict measurableSet_Iio]
  congr 1
  ext t
  constructor
  · rintro ⟨ht,ht'⟩
    exact ⟨ht'.1,ht⟩
  · intro ht
    exact ⟨ht.2,⟨ht.1,ht.2.trans hu.2⟩⟩

theorem original_double_abel_primitive (A : ℝ → ℝ) (h : ℝ)
    (hh : 0<h) (hA : Measurable A) (hAN : ∀ t ∈ Ioo (0:ℝ) h, 0≤A t)
    (hAI : IntegrableOn A (Ioo (0:ℝ) h)) :
    abel (halfAbel A) h = (Real.pi/2)*∫ t in Ioo (0:ℝ) h, A t := by
  let μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) h)
  let f := triangleKernel A h
  have hM : Measurable f := triangle_measurable A h hA
  have hSupp : ∀ᵐ t ∂μ, t ∈ Ioo (0:ℝ) h := ae_restrict_mem measurableSet_Ioo
  have hN : 0 ≤ᵐ[μ.prod μ] f := by
    apply (Measure.ae_prod_iff_ae_ae (p:=fun p => 0≤f p) (measurableSet_le measurable_const hM)).2
    filter_upwards [hSupp] with u hu
    filter_upwards [hSupp] with t ht
    change 0≤f (u,t)
    unfold f triangleKernel arcade
    split
    · exact mul_nonneg (hAN t ht) (inv_nonneg.mpr (by positivity))
    · exact le_rfl
  have hColumnL (t : ℝ) (ht : t ∈ Ioo (0:ℝ) h) :
      (∫⁻ u, ENNReal.ofReal (f (u,t)) ∂μ) = ENNReal.ofReal (A t*Real.pi) := by
    have hs : (fun u => ENNReal.ofReal (f (u,t))) =
        (Ioi t).indicator (fun u => ENNReal.ofReal (A t*arcade t h u)) := by
      funext u
      by_cases hu : t<u <;> simp [f,triangleKernel,hu]
    rw [hs,lintegral_indicator measurableSet_Ioi,upper_restrict h t ht]
    have hI := (original_arcsine_kernel_integrable t h ht.2).const_mul (A t)
    have hNon : ∀ᵐ u ∂volume.restrict (Ioo t h), 0≤A t*arcade t h u :=
      .of_forall fun u => mul_nonneg (hAN t ht) (by unfold arcade; positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hI hNon,integral_const_mul,
      original_arcsine_kernel_exact t h ht.2]
  have hLI : (∫⁻ p, ENNReal.ofReal (f p) ∂μ.prod μ) ≠ ∞ := by
    rw [lintegral_prod_symm' _ hM.ennreal_ofReal]
    have hE : (∫⁻ t, ∫⁻ u, ENNReal.ofReal (f (u,t)) ∂μ ∂μ) =
        ∫⁻ t, ENNReal.ofReal (A t*Real.pi) ∂μ :=
      lintegral_congr_ae (hSupp.mono fun t ht => hColumnL t ht)
    rw [hE]
    apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (hSupp.mono fun t ht => mul_nonneg (hAN t ht) Real.pi_pos.le)).2
    exact hAI.mul_const _
  have hI : Integrable f (μ.prod μ) :=
    (lintegral_ofReal_ne_top_iff_integrable hM.aestronglyMeasurable hN).1 hLI
  have hColumn (t : ℝ) (ht : t ∈ Ioo (0:ℝ) h) : (∫ u, f (u,t) ∂μ)= A t*Real.pi := by
    have he : (fun u => f (u,t)) = (Ioi t).indicator (fun u => A t*arcade t h u) := by
      funext u
      by_cases hu : t<u <;> simp [f,triangleKernel,hu]
    rw [he,integral_indicator measurableSet_Ioi,upper_restrict h t ht,
      integral_const_mul,original_arcsine_kernel_exact t h ht.2]
  have hRow (u : ℝ) (hu : u ∈ Ioo (0:ℝ) h) :
      (∫ t, f (u,t) ∂μ)=
         (∫ t in Ioo (0:ℝ) u, A t/Real.sqrt (u-t))/Real.sqrt (h-u) := by
    have he : (fun t => f (u,t)) = (Iio u).indicator (fun t => A t*arcade t h u) := by
      funext t
      by_cases ht : t<u <;> simp [f,triangleKernel,ht]
    rw [he,integral_indicator measurableSet_Iio,lower_restrict h u hu,← integral_div]
    apply integral_congr_ae
    exact .of_forall fun t => by unfold arcade; simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  have hF : (∫ u, ∫ t, f (u,t) ∂μ ∂μ) = ∫ t, ∫ u, f (u,t) ∂μ ∂μ :=
    integral_integral_swap hI
  have hRight : (∫ t, ∫ u, f (u,t) ∂μ ∂μ) = Real.pi*∫ t, A t ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact hSupp.mono fun t ht => (hColumn t ht).trans (mul_comm _ _)
  have hLeft : abel (halfAbel A) h = (1/2)*(∫ u, ∫ t, f (u,t) ∂μ ∂μ) := by
    rw [abel,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hSupp] with u hu
    rw [hRow u hu,halfAbel]
    ring
  rw [hLeft,hF,hRight]
  change (1/2)*(Real.pi*∫ t in Ioo (0:ℝ) h, A t) = _
  ring

theorem original_abel_recovers_amplitude (A : ℝ → ℝ) (H h : ℝ)
    (hh : h ∈ Ioo (0:ℝ) H) (hA : Measurable A) (hC : ContinuousOn A (Icc 0 H))
    (hAN : ∀ u ∈ Ioo (0:ℝ) H, 0≤A u) :
    HasDerivAt (abel (halfAbel A)) ((Real.pi/2)*A h) h := by
  have hCont : ContinuousAt A h :=
    (hC h (Ioo_subset_Icc_self hh)).continuousAt
      (mem_of_superset (Ioo_mem_nhds hh.1 hh.2) Ioo_subset_Icc_self)
  have hInt : IntervalIntegrable A volume 0 h :=
    (hC.mono (Icc_subset_Icc_right hh.2.le)).intervalIntegrable_of_Icc hh.1.le
  have hp := intervalIntegral.integral_hasDerivAt_right hInt hA.stronglyMeasurable.aestronglyMeasurable.stronglyMeasurableAtFilter hCont
  apply (hp.const_mul (Real.pi/2)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hh.1 hh.2] with u hu
  have hi : IntegrableOn A (Ioo (0:ℝ) u) := (hC.integrableOn_Icc).mono_set
    (fun y hy => ⟨hy.1.le,hy.2.le.trans hu.2.le⟩)
  rw [original_double_abel_primitive A u hu.1 hA
    (fun t ht => hAN t ⟨ht.1,ht.2.trans hu.2⟩) hi,
    ← integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le hu.1.le]

#print axioms original_double_abel_primitive
#print axioms original_abel_recovers_amplitude
end
end SAQG.Full.Dynamics.MovingShearAbelInverse
