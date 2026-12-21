import Dynamics.RingUniformHolonomyFourier
import Dynamics.RingOriginalTaylorMoments
import Mathlib.MeasureTheory.Integral.Prod

/-! Lines 6921–6923: all actual nonzero images vanish after the
prepared continuous angular average. The result is for the measured
ordered-pair measure, its proper-time integral, and every original
derivative (not an abstract chosen winding coefficient). -/
namespace SAQG.Full.Dynamics
open Set MeasureTheory Filter SAQG.Quantum SAQG.Causal
noncomputable section
set_option maxHeartbeats 2000000

local instance : SFinite ringTime := by unfold ringTime; infer_instance
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def originalInfiniteOrderedMoment (S : SpectralPort ι) (j : ℕ) (x a b z : ℝ) : ℝ :=
  ∫ q, ∫ t, (-(parameterFraction q.2))^j *
    (t^j * Real.exp (-(massSquaredMix q+parameterFraction q.2*z)*t))
    ∂ringTime ∂ringPhysicalPairMeasure S x a b

private theorem actual_zero_winding_integrand (j : ℕ) (θ l z : ℝ) (h : ℤ)
    (q : ResolvedPair) (t : ℝ) :
    ringDerivativeImage j θ l z h 0 q t =
    (-(parameterFraction q.2))^j *
      (t^j*Real.exp (-(massSquaredMix q+parameterFraction q.2*z)*t)) := by
  simp [ringDerivativeImage,ringPairImageTime,ringRadius]

private theorem actual_ring_angle_envelope (j : ℕ) (θ l z δ : ℝ) (h w : ℤ)
    (q : ResolvedPair) (t : ℝ) (hδ : 0<δ) (hl : 0<l) (hz : -(δ/2)<z)
    (hq : δ≤massSquaredMix q) (hu : q.2∈Ioo (0:ℝ) 1) (ht : 0<t) :
    ‖ringDerivativeImage j θ l z h w q t‖≤
      ringMomentEnvelopeTime (δ/2) j t*
        windingEnvelope (pointRingHeat (δ/2) (δ/2) (by positivity) le_rfl) l w := by
  let f := parameterFraction q.2
  have hf : 0≤f ∧ f≤1 := by
    unfold f parameterFraction
    exact ⟨mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le),by nlinarith [sq_nonneg (q.2-1/2)]⟩
  have hm : δ/2≤massSquaredMix q+f*z := by
    linarith [mul_le_mul_of_nonneg_left hz.le hf.1,
      mul_le_mul_of_nonneg_right hf.2 (show 0≤δ/2 by positivity)]
  have H := ring_actual_moment_envelope (massSquaredMix q+f*z) (δ/2) l j w t
    (by positivity) hm hl ht
  have he :
      ringDerivativeImage j θ l z h w q t=
      (-f)^j*(ringActualMomentBody (massSquaredMix q+f*z) l j w t*
        Real.cos ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*q.2)) := by
    unfold ringDerivativeImage ringPairImageTime ringActualMomentBody f
    ring
  rw [he,norm_mul,norm_mul,Real.norm_eq_abs ((-f)^j),abs_pow,abs_neg,abs_of_nonneg hf.1,
    Real.norm_eq_abs (Real.cos _)]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (pow_le_one₀ hf.1 hf.2)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans H)

private theorem holonomy_pair_image_measurable (j : ℕ) (l z : ℝ) (h w : ℤ) :
    Measurable (fun q : ℝ×(ResolvedPair×ℝ) => ringDerivativeImage j q.1 l z h w q.2.1 q.2.2) := by
  unfold ringDerivativeImage ringPairImageTime ringRadius massSquaredMix mix parameterFraction
  fun_prop

theorem original_uniform_holonomy_ordered_moment (S : SpectralPort ι) (j : ℕ)
    (x a b l δ z : ℝ) (h : ℤ) (hδ : 0<δ) (hl : 0<l) (hz : -(δ/2)<z)
    (hg : ∀ i,δ≤S.mass i^2) :
    uniformHolonomyAverage (fun θ => ringLoadedImageDerivative S j x a b θ l h z)=
      originalInfiniteOrderedMoment S j x a b z := by
  let ν := ringPhysicalPairMeasure S x a b
  let μ := ν.prod ringTime
  let P := pointRingHeat (δ/2) (δ/2) (by positivity) le_rfl
  let E := ringMomentEnvelopeTime (δ/2) j
  let B := windingEnvelope P l
  let H := fun (w : ℤ) (θ : ℝ) (p : ResolvedPair×ℝ) =>
    ringDerivativeImage j θ l z h w p.1 p.2
  let f := fun (w : ℤ) θ => ∫ p,H w θ p ∂μ
  let G := fun (w : ℤ) (p : ResolvedPair×ℝ) => E p.2*B w
  let N := fun w => (ν.real univ*(∫ t,E t ∂ringTime))*B w
  let hHol : IsFiniteMeasure holonomyVolume := by
    constructor
    unfold holonomyVolume
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
    exact ENNReal.ofReal_lt_top
  have hE : Integrable E ringTime := ringMomentEnvelopeTime_integrable _ _ (by positivity)
  have hGi (w : ℤ) : Integrable (G w) μ :=
    (memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hE).comp_snd ν)).mul_const _
  have hDom (w : ℤ) (θ : ℝ) (q : ResolvedPair) (t : ℝ)
      (hq : δ≤massSquaredMix q ∧ q.2∈Ioo (0:ℝ) 1) (ht : 0<t) :
      ‖H w θ (q,t)‖≤G w (q,t) :=
    actual_ring_angle_envelope j θ l z δ h w q t hδ hl hz hq.1 hq.2 ht
  have hS := (ring_physical_pair_mass_gap S x a b δ hg).and (ring_physical_pair_fraction S x a b)
  have hHM (w : ℤ) : Measurable (Function.uncurry (H w)) := holonomy_pair_image_measurable _ _ _ _ _
  have hGM (w : ℤ) : Measurable (G w) := by unfold G E ringMomentEnvelopeTime; fun_prop
  have hHi (w : ℤ) (θ : ℝ) : Integrable (H w θ) μ := by
    have hM := (hHM w).comp (measurable_const.prodMk measurable_id : Measurable (fun p : ResolvedPair×ℝ => (θ,p)))
    refine (hGi w).mono' hM.aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hM.norm (hGM w))).2
    filter_upwards [hS] with q hq
    filter_upwards [ringTime_ae] with t ht
    exact hDom w θ q t hq ht
  have hEqG (w : ℤ) : (∫ p,G w p ∂μ)=N w := by
    rw [integral_prod _ (hGi w)]
    simp_rw [G,integral_mul_const,integral_const,smul_eq_mul]
    unfold N
    ring
  have hNi : Summable N := (windingEnvelope_summable P l hl).mul_left _
  have hBound (w : ℤ) (θ : ℝ) : ‖f w θ‖≤N w := by
    rw [←hEqG]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hM := (hHM w).comp (measurable_const.prodMk measurable_id : Measurable (fun p : ResolvedPair×ℝ => (θ,p)))
    apply integral_mono_ae (hHi w θ).norm (hGi w)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hM.norm (hGM w))).2
    filter_upwards [hS] with q hq
    filter_upwards [ringTime_ae] with t ht
    exact hDom w θ q t hq ht
  have hf (w : ℤ) : Measurable (f w) :=
    (hHM w).stronglyMeasurable.integral_prod_right.measurable
  have hFull (w : ℤ) : Integrable (Function.uncurry (H w)) (holonomyVolume.prod μ) := by
    have hE' : Integrable (fun p : ℝ×(ResolvedPair×ℝ) => G w p.2) (holonomyVolume.prod μ) :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (hGi w)).comp_snd holonomyVolume)
    refine hE'.mono' (hHM w).aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (hHM w).norm ((hGM w).comp measurable_snd))).2
    filter_upwards with θ
    have hM := (hHM w).comp (measurable_const.prodMk measurable_id : Measurable (fun p : ResolvedPair×ℝ => (θ,p)))
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hM.norm (hGM w))).2
    filter_upwards [hS] with q hq
    filter_upwards [ringTime_ae] with t ht
    exact hDom w θ q t hq ht
  have hA (w : ℤ) : uniformHolonomyAverage (f w)=
      if w=0 then originalInfiniteOrderedMoment S j x a b z else 0 := by
    by_cases hw : w=0
    · subst w
      have he : f 0=(fun _ => originalInfiniteOrderedMoment S j x a b z) := by
        funext θ
        unfold f originalInfiniteOrderedMoment
        rw [integral_prod _ (hHi 0 θ)]
        simp only [H,actual_zero_winding_integrand]
        rfl
      rw [he,uniformHolonomyAverage_const,ite_eq_left rfl]
    · rw [ite_eq_right hw]
      unfold uniformHolonomyAverage f
      rw [integral_integral_swap (hFull w),div_eq_mul_inv,←integral_mul_const]
      apply integral_eq_zero_of_ae
      exact ae_of_all _ (fun p => by
        change (∫ θ, H w θ p ∂holonomyVolume)*holonomyPeriod⁻¹=0
        have he : (fun θ => H w θ p)=fun θ =>
            ((-(parameterFraction p.1.2))^j*(p.2^j*
              (Real.exp (-(massSquaredMix p.1+parameterFraction p.1.2*z)*p.2)*
               Real.exp (-ringRadius w l p.2))))*
              Real.cos ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*p.1.2) := by
          funext θ
          unfold H ringDerivativeImage ringPairImageTime
          ring
        rw [he]
        rw [←div_eq_mul_inv]
        change uniformHolonomyAverage (fun θ => _*Real.cos ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*p.1.2))=0
        rw [uniformHolonomyAverage_scale,uniformHolonomyAverage_shiftedCos,ite_eq_right hw,mul_zero])
  have he : (fun θ => ringLoadedImageDerivative S j x a b θ l h z)=(fun θ => ∑' w,f w θ) := by
    funext θ
    unfold ringLoadedImageDerivative
    apply tsum_congr
    intro w
    unfold f
    rw [integral_prod _ (hHi w θ)]
  rw [he,uniformHolonomyAverage_tsum f N hf hNi hBound]
  simp_rw [hA]
  exact tsum_ite_eq _ _

theorem original_uniform_holonomy_propagating_quotient (S : SpectralPort ι)
    (M x a b l δ z : ℝ) (h : ℤ) (hδ : 0<δ) (hl : 0<l) (hz : -(δ/2)<z)
    (hg : ∀ i,δ≤S.mass i^2) :
    uniformHolonomyAverage (fun θ => ringLoadedImageQuotient S M x a b θ l h z)=
      (M/(32*Real.pi^2))*originalInfiniteOrderedMoment S 0 x a b z := by
  have h0 (θ : ℝ) : ringLoadedImageQuotient S M x a b θ l h z=
      (M/(32*Real.pi^2))*ringLoadedImageDerivative S 0 x a b θ l h z := by
    simp [ringLoadedImageQuotient,ringLoadedImageDerivative,ringDerivativeImage]
  simp_rw [h0]
  rw [uniformHolonomyAverage_scale,original_uniform_holonomy_ordered_moment S 0 x a b l δ z h hδ hl hz hg]

theorem original_uniform_holonomy_homogeneous_Taylor (S : SpectralPort ι)
    (M x a b l δ : ℝ) (hδ : 0<δ) (hl : 0<l) (hg : ∀ i,δ≤S.mass i^2) (j : ℕ) :
    uniformHolonomyAverage (fun θ => iteratedDerivWithin j
      (ringLoadedImageQuotient S M x a b θ l 0) (Ioi (-(δ/2))) 0/(j.factorial:ℝ))=
      (M/(32*Real.pi^2))*∫ q, (-(parameterFraction q.2))^j/(massSquaredMix q)^(j+1)
        ∂ringPhysicalPairMeasure S x a b := by
  have h0 : -(δ/2)<(0:ℝ) := by linarith
  have he (θ : ℝ) :
      iteratedDerivWithin j (ringLoadedImageQuotient S M x a b θ l 0)
          (Ioi (-(δ/2))) 0/(j.factorial:ℝ)=
        ((M/(32*Real.pi^2))/(j.factorial:ℝ))*ringLoadedImageDerivative S j x a b θ l 0 0 := by
    rw [ring_original_image_iteratedDeriv S M x a b θ l δ 0 hδ hl hg j 0 h0]
    ring
  simp_rw [he]
  rw [uniformHolonomyAverage_scale,original_uniform_holonomy_ordered_moment S j x a b l δ 0 0 hδ hl h0 hg]
  have hf : (j.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  unfold originalInfiniteOrderedMoment
  rw [show (M/(32*Real.pi^2))/(j.factorial:ℝ)=
    (M/(32*Real.pi^2))*(j.factorial:ℝ)⁻¹ by ring,mul_assoc,←integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [ring_physical_pair_mass_gap S x a b δ hg] with q hq
  rw [mul_zero,add_zero,integral_const_mul,
      ring_zero_winding_moment _ (hδ.trans_le hq) j]
  field_simp [hf]

#print axioms original_uniform_holonomy_ordered_moment
#print axioms original_uniform_holonomy_propagating_quotient
#print axioms original_uniform_holonomy_homogeneous_Taylor
end
end SAQG.Full.Dynamics
