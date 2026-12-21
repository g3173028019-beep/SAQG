import Dynamics.RingMeasuredPairTransport
import Dynamics.RingWindingMomentEnvelope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-! The exact finite image extension is continuous through the null
point; the same gap controls both signs of z in a neighborhood. -/
noncomputable section
open MeasureTheory Set Filter Topology SAQG.Quantum SAQG.Causal
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ringLoadedImageQuotient (S : SpectralPort ι) (M x a b θ l : ℝ)
    (h : ℤ) (z : ℝ) : ℝ :=
  (M/(32*Real.pi^2)) *
    (∑' w : ℤ, ∫ q, ∫ t,
      ringPairImageTime (massSquaredMix q + parameterFraction q.2*z) θ l q.2 h w t
        ∂ringTime ∂ringPhysicalPairMeasure S x a b)

theorem ring_loaded_image_quotient_continuousAt_zero (S : SpectralPort ι)
    (M x a b θ l δ : ℝ) (h : ℤ) (hδ : 0 < δ) (hl : 0 < l)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    ContinuousAt (ringLoadedImageQuotient S M x a b θ l h) 0 := by
  let μ := ringPhysicalPairMeasure S x a b
  let g := δ/2
  have hg₀ : 0 < g := by unfold g; positivity
  let P := pointRingHeat g g hg₀ le_rfl
  let E := ringMomentEnvelopeTime g 0
  let B := fun w => windingEnvelope P l w
  let F := fun (z : ℝ) (w : ℤ) (q : ResolvedPair) (t : ℝ) =>
    ringPairImageTime (massSquaredMix q + parameterFraction q.2*z) θ l q.2 h w t
  let valid := {q : ResolvedPair | δ ≤ massSquaredMix q ∧ q.2 ∈ Ioo (0:ℝ) 1}
  have hv : ∀ᵐ q ∂μ, q ∈ valid := by
    filter_upwards [ring_physical_pair_mass_gap S x a b δ hg,ring_physical_pair_fraction S x a b] with q hq hu
    exact ⟨hq,hu⟩
  have hNz : ∀ᶠ z : ℝ in 𝓝 0, -g < z := Ioi_mem_nhds (neg_lt_zero.mpr hg₀)
  have hb (z : ℝ) (hz : -g < z) (w : ℤ) (q : ResolvedPair) (hq : q ∈ valid)
      (t : ℝ) (ht : 0 < t) : ‖F z w q t‖ ≤ E t*B w := by
    let f := parameterFraction q.2
    have hf : 0 ≤ f ∧ f ≤ 1 := by
      unfold f parameterFraction
      have hu := hq.2
      constructor
      · exact mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)
      · nlinarith [sq_nonneg (q.2-1/2)]
    have hm : g ≤ massSquaredMix q+f*z := by
      have HG := mul_le_mul_of_nonneg_left hz.le hf.1
      have HE := mul_le_mul_of_nonneg_right hf.2 hg₀.le
      have hh : δ ≤ massSquaredMix q := hq.1
      dsimp [g] at *
      linarith
    have H := ring_actual_moment_envelope (massSquaredMix q+f*z) g l 0 w t hg₀ hm hl ht
    unfold F ringPairImageTime
    rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (Real.abs_cos_le_one ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*q.2))).trans ?_
    simpa only [ringActualMomentBody,pow_zero,one_mul,E,B,P,f] using H
  have hE : Integrable E ringTime := ringMomentEnvelopeTime_integrable g 0 hg₀
  have hB : Summable B := windingEnvelope_summable P l hl
  have hM (z : ℝ) (w : ℤ) :
      Measurable (fun q : ResolvedPair×ℝ => F z w q.1 q.2) := by
    unfold F ringPairImageTime massSquaredMix mix parameterFraction ringRadius
    fun_prop
  have hInner (w : ℤ) (q : ResolvedPair) (hq : q ∈ valid) :
      Tendsto (fun z => ∫ t, F z w q t ∂ringTime) (𝓝 0)
        (𝓝 (∫ t, F 0 w q t ∂ringTime)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => E t*B w)
    · apply Eventually.of_forall
      intro z
      exact ((hM z w).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · filter_upwards [hNz] with z hz
      exact ringTime_ae.mono fun t ht => hb z hz w q hq t ht
    · exact hE.mul_const _
    · apply Eventually.of_forall
      intro t
      have H : Continuous (fun z => F z w q t) := by
        unfold F ringPairImageTime
        fun_prop
      exact H.continuousAt.tendsto
  let C := fun w => (∫ t, E t ∂ringTime)*B w
  have hN (z : ℝ) (hz : -g < z) (w : ℤ) (q : ResolvedPair) (hq : q ∈ valid) :
      ‖∫ t, F z w q t ∂ringTime‖ ≤ C w := by
    have hi : Integrable (F z w q) ringTime :=
      (hE.mul_const (B w)).mono'
        (((hM z w).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (ringTime_ae.mono fun t ht => hb z hz w q hq t ht)
    refine (norm_integral_le_integral_norm _).trans ?_
    unfold C
    rw [← integral_mul_const]
    exact integral_mono_ae hi.norm (hE.mul_const _) (ringTime_ae.mono fun t ht => hb z hz w q hq t ht)
  have hOuter (w : ℤ) :
      Tendsto (fun z => ∫ q, ∫ t, F z w q t ∂ringTime ∂μ) (𝓝 0)
        (𝓝 (∫ q, ∫ t, F 0 w q t ∂ringTime ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C w)
    · exact Eventually.of_forall fun z => (hM z w).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · filter_upwards [hNz] with z hz
      exact hv.mono fun q hq => hN z hz w q hq
    · exact integrable_const _
    · exact hv.mono fun q hq => hInner w q hq
  have hC : Summable (fun w => (μ.real univ)*C w) := (hB.mul_left _).mul_left _
  have hAll := tendsto_tsum_of_dominated_convergence hC hOuter (by
    filter_upwards [hNz] with z hz
    intro w
    have hi : Integrable (fun q => ∫ t, F z w q t ∂ringTime) μ :=
      (integrable_const (C w)).mono'
        ((hM z w).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
        (hv.mono fun q hq => hN z hz w q hq)
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae hi.norm (integrable_const (C w))
      (hv.mono fun q hq => hN z hz w q hq)).trans_eq ?_
    simp)
  exact hAll.const_mul (M/(32*Real.pi^2))

theorem ring_loaded_null_extension_derivative (S : SpectralPort ι)
    (M x a b θ l δ : ℝ) (h : ℤ) (hδ : 0 < δ) (hl : 0 < l)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    HasDerivAt (fun z => z * ringLoadedImageQuotient S M x a b θ l h z)
      (ringLoadedImageQuotient S M x a b θ l h 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have H := (ring_loaded_image_quotient_continuousAt_zero S M x a b θ l δ h hδ hl hg).tendsto
  apply (H.mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ : Set ℝ)))).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := by simpa using hz
  rw [slope_def_field]
  simp [hz']

#print axioms ring_loaded_image_quotient_continuousAt_zero
#print axioms ring_loaded_null_extension_derivative
end SAQG.Full.Dynamics
