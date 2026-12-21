import Dynamics.RingPairBaseLaw
import Dynamics.RingNullPairSymmetry
import Dynamics.RingMeasuredHarmonicLimit
import Dynamics.RingRigidPhysicalNull

/-! Exact original measured angular-phase identification and the
large-harmonic limit of the actual null slope. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory SAQG.Quantum
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem phase_test_measurable (θ t δ : ℝ) (n : ℤ) :
    Measurable (fun q : ResolvedPair =>
      Real.exp (-t*max δ (massSquaredMix q))*Real.cos (θ+(n:ℝ)*(2*Real.pi)*q.2)) := by
  unfold massSquaredMix mix
  fun_prop

theorem ring_original_null_phase_at_time (S : SpectralPort ι)
    (x a b θ t δ : ℝ) (n : ℤ) (hδ : 0 < δ) (ht : 0 < t)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    let μ := ringPhysicalPairMeasure S x a b
    (∫ q, Real.exp (-t*massSquaredMix q)*Real.cos (θ+(n:ℝ)*(2*Real.pi)*q.2) ∂μ) =
    (∫ q, Real.exp (-t*massSquaredMix q)*(Real.cos θ*Real.cos ((n:ℝ)*(2*Real.pi)*q.2)) ∂μ) := by
  intro μ
  let F := fun q : ResolvedPair =>
    Real.exp (-t*max δ (massSquaredMix q))*Real.cos (θ+(n:ℝ)*(2*Real.pi)*q.2)
  let G := fun q : ResolvedPair =>
    Real.exp (-t*max δ (massSquaredMix q))*(Real.cos θ*Real.cos ((n:ℝ)*(2*Real.pi)*q.2))
  have hM : Measurable F := phase_test_measurable θ t δ n
  have hN : Measurable G := by unfold G massSquaredMix mix; fun_prop
  have hf (q : ResolvedPair) : ‖F q‖ ≤ 1 := by
    have H : Real.exp (-t*max δ (massSquaredMix q)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
        (hδ.le.trans (le_max_left _ _)))
    unfold F
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs (Real.cos _)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans H
  have hg' (q : ResolvedPair) : ‖G q‖ ≤ 1 := by
    have H : Real.exp (-t*max δ (massSquaredMix q)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
        (hδ.le.trans (le_max_left _ _)))
    unfold G
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,norm_mul,
      Real.norm_eq_abs (Real.cos θ),Real.norm_eq_abs (Real.cos ((n:ℝ)*(2*Real.pi)*q.2))]
    have hc : |Real.cos θ| * |Real.cos ((n:ℝ)*(2*Real.pi)*q.2)| ≤ 1 :=
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)
    exact (mul_le_of_le_one_right (Real.exp_pos _).le hc).trans H
  have hfi : Integrable F μ := (integrable_const (1:ℝ)).mono' hM.aestronglyMeasurable (Eventually.of_forall hf)
  have hgi : Integrable G μ := (integrable_const (1:ℝ)).mono' hN.aestronglyMeasurable (Eventually.of_forall hg')
  have hL : (∫ q, Real.exp (-t*massSquaredMix q)*Real.cos (θ+(n:ℝ)*(2*Real.pi)*q.2) ∂μ) =
      ∫ q, F q ∂μ := by
    apply integral_congr_ae
    filter_upwards [ring_physical_pair_mass_gap S x a b δ hg] with q hq
    unfold F
    rw [max_eq_right hq]
  have hR : (∫ q, Real.exp (-t*massSquaredMix q)*(Real.cos θ*Real.cos ((n:ℝ)*(2*Real.pi)*q.2)) ∂μ) =
      ∫ q, G q ∂μ := by
    apply integral_congr_ae
    filter_upwards [ring_physical_pair_mass_gap S x a b δ hg] with q hq
    unfold G
    rw [max_eq_right hq]
  rw [hL,hR]
  unfold μ ringPhysicalPairMeasure at hfi hgi ⊢
  rw [Measure.comp_eq_comp_const_apply] at hfi hgi ⊢
  rw [Kernel.integral_comp hfi,Kernel.integral_comp hgi,Kernel.const_apply]
  apply integral_congr_ae
  filter_upwards with r
  unfold ringPhysicalPairKernel
  rw [Kernel.comap_apply]
  exact ring_conditional_physical_null_phase S _ θ t δ _ n hδ ht hg

private theorem original_image_integrable_prod (S : SpectralPort ι) (x a b θ l δ : ℝ)
    (h w : ℤ) (hδ : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    Integrable (fun tq : ℝ×ResolvedPair =>
      ringPairImageTime (massSquaredMix tq.2) θ l tq.2.2 h w tq.1)
      (ringTime.prod (ringPhysicalPairMeasure S x a b)) := by
  let μ := ringPhysicalPairMeasure S x a b
  let E := fun t : ℝ => Real.exp (-δ*t)
  have hE : Integrable E ringTime := integrableOn_exp_mul_Ioi (a:= -δ) (neg_lt_zero.mpr hδ) 0
  have hb' : Integrable (fun q : ℝ×ResolvedPair => E q.1) (ringTime.prod μ) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hE).comp_fst μ)
  apply hb'.mono'
  · unfold ringPairImageTime ringRadius massSquaredMix mix
    fun_prop
  · refine (Measure.ae_prod_iff_ae_ae (measurableSet_le
      (by unfold ringPairImageTime ringRadius massSquaredMix mix; fun_prop)
      (by unfold E; fun_prop))).2 ?_
    filter_upwards [ringTime_ae] with t ht
    filter_upwards [ring_physical_pair_mass_gap S x a b δ hg] with q hq
    unfold ringPairImageTime E
    have hr : 0 ≤ ringRadius w l t := by unfold ringRadius; positivity
    rw [norm_mul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs (Real.cos _)]
    have H := mul_le_of_le_one_right
      (show 0 ≤ Real.exp (-massSquaredMix q*t)*Real.exp (-ringRadius w l t) by positivity)
      (Real.abs_cos_le_one ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*q.2))
    refine H.trans ?_
    calc
      _ ≤ Real.exp (-massSquaredMix q*t)*1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_one]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hq) ht.le)

theorem ring_original_null_winding_as_even_image (S : SpectralPort ι)
    (x a b θ l δ : ℝ) (h w : ℤ) (hδ : 0 < δ) (hl : 0 < l)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    (∫ q, ∫ t, ringPairImageTime (massSquaredMix q) θ l q.2 h w t ∂ringTime
        ∂ringPhysicalPairMeasure S x a b) =
    (∫ q, ∫ t, ringEvenImageNull q.1 q.2 θ l h w t ∂ringTime
        ∂ringPairBaseMeasure S x a b) := by
  letI : IsProbabilityMeasure parameterMeasure := parameter_probability
  let μ := ringPhysicalPairMeasure S x a b
  let ν := ringPairBaseMeasure S x a b
  let E := ringHeatEnvelope (pointRingHeat δ δ hδ le_rfl)
  let W := windingEnvelope (pointRingHeat δ δ hδ le_rfl) l w
  have hE := ringHeatEnvelope_int (pointRingHeat δ δ hδ le_rfl)
  have hbound : Integrable (fun tq : ℝ×(ℝ×ℝ) => E tq.1*W) (ringTime.prod ν) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (hE.mul_const W)).comp_fst ν)
  have hGm : Measurable (fun tq : ℝ×(ℝ×ℝ) => ringEvenImageNull tq.2.1 tq.2.2 θ l h w tq.1) := by
    have HH : Measurable (fun p : (ℝ×(ℝ×ℝ))×ℝ =>
        windingPairWeight p.1.2.1 p.1.2.2 p.1.1 0 p.2 *
        Real.cos (((w*h:ℤ):ℝ)*(2*Real.pi)*p.2)) := by
      unfold windingPairWeight mixedWindingMass
      fun_prop
    have hint : Measurable (fun tq : ℝ×(ℝ×ℝ) => ∫ u in (0:ℝ)..1,
        windingPairWeight tq.2.1 tq.2.2 tq.1 0 u *
          Real.cos (((w*h:ℤ):ℝ)*(2*Real.pi)*u)) := by
      simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),parameterMeasure] using
        (HH.stronglyMeasurable.integral_prod_right' (ν:=parameterMeasure)).measurable
    unfold ringEvenImageNull ringRadius
    exact (show Measurable (fun tq : ℝ×(ℝ×ℝ) =>
      Real.cos ((w:ℝ)*θ)*Real.exp (-(((w:ℝ)*l)^2/(4*tq.1)))) by fun_prop).mul hint
  have hi : Integrable (fun tq : ℝ×(ℝ×ℝ) => ringEvenImageNull tq.2.1 tq.2.2 θ l h w tq.1)
      (ringTime.prod ν) := by
    apply hbound.mono' hGm.aestronglyMeasurable
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hGm.norm
      (by unfold E W ringHeatEnvelope; fun_prop))).2 ?_
    filter_upwards [ringTime_ae] with t ht
    filter_upwards [ring_pair_base_gap S x a b δ hg] with q hq
    exact ring_even_image_null_bound _ _ _ _ _ _ _ _ hδ hq.1 hq.2 hl ht
  have hlSwap := integral_integral_swap (μ:=ringTime) (ν:=μ)
    (f:=fun t q => ringPairImageTime (massSquaredMix q) θ l q.2 h w t)
    (original_image_integrable_prod S x a b θ l δ h w hδ hg)
  have hrSwap := integral_integral_swap (μ:=ringTime) (ν:=ν)
    (f:=fun t (q : ℝ×ℝ) => ringEvenImageNull q.1 q.2 θ l h w t) hi
  refine hlSwap.symm.trans (Eq.trans ?_ hrSwap)
  apply integral_congr_ae
  filter_upwards [ringTime_ae] with t ht
  let n := w*h
  let χ := fun q : ResolvedPair =>
    Real.exp (-t*massSquaredMix q)*(Real.cos ((w:ℝ)*θ)*Real.cos ((n:ℝ)*(2*Real.pi)*q.2))
  have hχ : Measurable χ := by unfold χ massSquaredMix mix; fun_prop
  have hχi : Integrable χ μ := by
    apply (integrable_const (1:ℝ)).mono' hχ.aestronglyMeasurable
    filter_upwards [ring_physical_pair_mass_gap S x a b δ hg] with q hq
    unfold χ
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,norm_mul,
      Real.norm_eq_abs (Real.cos _),Real.norm_eq_abs (Real.cos _)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (Real.abs_cos_le_one _))).trans
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (hδ.le.trans hq)))
  have hφ := ring_original_null_phase_at_time S x a b ((w:ℝ)*θ) t δ n hδ ht hg
  have hν : μ = ν.prod parameterMeasure := ring_pair_fraction_product S x a b
  calc
    _ = Real.exp (-ringRadius w l t) *
        (∫ q, Real.exp (-t*massSquaredMix q)*Real.cos ((w:ℝ)*θ+(n:ℝ)*(2*Real.pi)*q.2) ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with q
      unfold ringPairImageTime n
      rw [show -massSquaredMix q*t = -t*massSquaredMix q by ring]
      rw [show 2*Real.pi*((w*h:ℤ):ℝ)*q.2 = ((w*h:ℤ):ℝ)*(2*Real.pi)*q.2 by ring]
      ac_rfl
    _ = Real.exp (-ringRadius w l t)*(∫ q, χ q ∂μ) := by rw [hφ]
    _ = _ := by
      rw [hν] at hχi ⊢
      rw [integral_prod _ hχi,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with q
      unfold χ ringEvenImageNull
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_const_mul, ← integral_const_mul]
      change ∫ u, _ ∂parameterMeasure = ∫ u, _ ∂parameterMeasure
      apply integral_congr_ae
      filter_upwards with u
      unfold massSquaredMix windingPairWeight mixedWindingMass mix n
      simp only [mul_zero,add_zero]
      rw [show (1-u)*q.1+u*q.2=u*q.2+(1-u)*q.1 by ring]
      ring

theorem ring_original_null_slope_high_harmonic (S : SpectralPort ι)
    (M x a b θ l δ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2) :
    Tendsto (fun h : ℕ => ringLoadedImageQuotient S M x a b θ l (h:ℤ) 0) atTop
      (𝓝 ((M/(4*Real.pi))*infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg))) := by
  let ν := ringPairBaseMeasure S x a b
  have H := (ring_measured_even_image_harmonic_limit ν Prod.fst Prod.snd θ l δ hδ hl
      measurable_fst measurable_snd (ring_pair_base_gap S x a b δ hg)).const_mul
        (M/(32*Real.pi^2))
  have hz : (∫ q, ∫ t, ringEvenImageNull q.1 q.2 θ l 0 0 t ∂ringTime ∂ν) =
      (8*Real.pi)*infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg) := by
    rw [← ring_original_null_winding_as_even_image S x a b θ l δ 0 0 hδ hl hg]
    exact original_null_zero_image_line_density S x a b δ l θ 0 ha hb hδ hg
  rw [hz, show (M/(32*Real.pi^2))*((8*Real.pi)*
      infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg)) =
      (M/(4*Real.pi))*infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg)
        by field_simp [Real.pi_ne_zero]; ring] at H
  refine H.congr (fun h => ?_)
  unfold ringLoadedImageQuotient
  simp_rw [mul_zero,add_zero,ring_original_null_winding_as_even_image S x a b θ l δ (h:ℤ) _ hδ hl hg]
  rfl

#print axioms ring_original_null_phase_at_time
#print axioms ring_original_null_winding_as_even_image
#print axioms ring_original_null_slope_high_harmonic
end SAQG.Full.Dynamics
