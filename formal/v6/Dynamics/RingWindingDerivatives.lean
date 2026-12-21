import Dynamics.RingNullContinuity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries

/-! All derivatives of the actual uncut propagation quotient, for the
same mass gap on a two-sided interval around the null pole. -/
noncomputable section
open MeasureTheory Set Filter Topology SAQG.Quantum SAQG.Causal
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ringDerivativeImage (j : ℕ) (θ l z : ℝ) (h w : ℤ) (q : ResolvedPair) (t : ℝ) : ℝ :=
  (-(parameterFraction q.2))^j * (t^j *
    ringPairImageTime (massSquaredMix q+parameterFraction q.2*z) θ l q.2 h w t)

def ringLoadedImageDerivative (S : SpectralPort ι) (j : ℕ) (x a b θ l : ℝ)
    (h : ℤ) (z : ℝ) : ℝ :=
  ∑' w : ℤ, ∫ q, ∫ t, ringDerivativeImage j θ l z h w q t
    ∂ringTime ∂ringPhysicalPairMeasure S x a b

private theorem ringDerivativeImage_deriv (j : ℕ) (θ l z : ℝ) (h w : ℤ)
    (q : ResolvedPair) (t : ℝ) :
    HasDerivAt (fun s => ringDerivativeImage j θ l s h w q t)
      (ringDerivativeImage (j+1) θ l z h w q t) z := by
  have H : HasDerivAt (fun s => -(massSquaredMix q + parameterFraction q.2*s)*t)
      (-(parameterFraction q.2)*t) z := by
    simpa only [id,one_mul,mul_one,Pi.neg_apply] using
      (((hasDerivAt_id z).const_mul (parameterFraction q.2)).const_add (massSquaredMix q)).neg.mul_const t
  have H₁ := H.exp.mul_const (Real.exp (-ringRadius w l t))
  have H₂ := H₁.mul_const (Real.cos ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*q.2))
  have HQ := H₂.const_mul ((-(parameterFraction q.2))^j*t^j)
  convert HQ using 1
  · funext s
    unfold ringDerivativeImage ringPairImageTime
    ring
  · unfold ringDerivativeImage ringPairImageTime
    rw [pow_succ,pow_succ]
    ring

private theorem ringDerivativeImage_measurable (j : ℕ) (θ l z : ℝ) (h w : ℤ) :
    Measurable (fun qt : ResolvedPair×ℝ => ringDerivativeImage j θ l z h w qt.1 qt.2) := by
  unfold ringDerivativeImage ringPairImageTime massSquaredMix mix parameterFraction ringRadius
  fun_prop

private theorem ringDerivativeImage_bound (j : ℕ) (θ l z δ : ℝ) (h w : ℤ)
    (q : ResolvedPair) (t : ℝ) (hδ : 0 < δ) (hl : 0 < l) (hz : -(δ/2) < z)
    (hq : δ ≤ massSquaredMix q) (hu : q.2 ∈ Ioo (0:ℝ) 1) (ht : 0 < t) :
    ‖ringDerivativeImage j θ l z h w q t‖ ≤
      ringMomentEnvelopeTime (δ/2) j t *
        windingEnvelope (pointRingHeat (δ/2) (δ/2) (by positivity) le_rfl) l w := by
  let f := parameterFraction q.2
  have hf : 0 ≤ f ∧ f ≤ 1 := by
    unfold f parameterFraction
    exact ⟨mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le),
      by nlinarith [sq_nonneg (q.2-1/2)]⟩
  have hm : δ/2 ≤ massSquaredMix q+f*z := by
    linarith [mul_le_mul_of_nonneg_left hz.le hf.1,
      mul_le_mul_of_nonneg_right hf.2 (show 0 ≤ δ/2 by positivity)]
  have H := ring_actual_moment_envelope (massSquaredMix q+f*z) (δ/2) l j w t
    (by positivity) hm hl ht
  unfold ringDerivativeImage ringPairImageTime
  change ‖(-f)^j * (t^j * ((Real.exp (-(massSquaredMix q+f*z)*t) *
    Real.exp (-ringRadius w l t))*Real.cos ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*q.2)))‖ ≤ _
  rw [show t^j * ((Real.exp (-(massSquaredMix q+f*z)*t) * Real.exp (-ringRadius w l t))*
      Real.cos ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*q.2)) =
      ringActualMomentBody (massSquaredMix q+f*z) l j w t *
        Real.cos ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*q.2) by unfold ringActualMomentBody; ring]
  rw [norm_mul, norm_mul, Real.norm_eq_abs ((-f)^j), abs_pow, abs_neg,
    abs_of_nonneg hf.1, Real.norm_eq_abs (Real.cos _)]
  have hcos := Real.abs_cos_le_one ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*q.2)
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (abs_nonneg _))
        (pow_le_one₀ hf.1 hf.2)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hcos).trans H)

set_option maxHeartbeats 1000000 in
theorem ring_loaded_derivative_step (S : SpectralPort ι)
    (j : ℕ) (x a b θ l δ z : ℝ) (h : ℤ) (hδ : 0 < δ) (hl : 0 < l)
    (hz : -(δ/2) < z) (hg : ∀ i, δ ≤ S.mass i^2) :
    HasDerivAt (ringLoadedImageDerivative S j x a b θ l h)
      (ringLoadedImageDerivative S (j+1) x a b θ l h z) z := by
  let μ := ringPhysicalPairMeasure S x a b
  let s := Ioi (-(δ/2))
  let P := pointRingHeat (δ/2) (δ/2) (by positivity) le_rfl
  let E := fun i => ringMomentEnvelopeTime (δ/2) i
  let B := fun w => windingEnvelope P l w
  let G := fun i v w q => ∫ t, ringDerivativeImage i θ l v h w q t ∂ringTime
  let V := fun i v w => ∫ q, G i v w q ∂μ
  have hv := (ring_physical_pair_mass_gap S x a b δ hg).and
    (ring_physical_pair_fraction S x a b)
  have hE (i : ℕ) : Integrable (E i) ringTime :=
    ringMomentEnvelopeTime_integrable (δ/2) i (by positivity)
  have hGm (i : ℕ) (v : ℝ) (w : ℤ) : AEStronglyMeasurable (G i v w) μ :=
    (ringDerivativeImage_measurable i θ l v h w).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hm (i : ℕ) (v : ℝ) (w : ℤ) (q : ResolvedPair) :
      AEStronglyMeasurable (ringDerivativeImage i θ l v h w q) ringTime :=
    ((ringDerivativeImage_measurable i θ l v h w).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hi (i : ℕ) (v : ℝ) (hs : v ∈ s) (w : ℤ) (q : ResolvedPair)
      (hq : δ ≤ massSquaredMix q ∧ q.2 ∈ Ioo (0:ℝ) 1) :
      Integrable (ringDerivativeImage i θ l v h w q) ringTime :=
    ((hE i).mul_const (B w)).mono' (hm i v w q)
      (ringTime_ae.mono fun t ht => ringDerivativeImage_bound i θ l v δ h w q t hδ hl hs hq.1 hq.2 ht)
  let C := fun i w => (∫ t, E i t ∂ringTime)*B w
  have hGBound (i : ℕ) (v : ℝ) (hs : v ∈ s) (w : ℤ) (q : ResolvedPair)
      (hq : δ ≤ massSquaredMix q ∧ q.2 ∈ Ioo (0:ℝ) 1) :
      ‖G i v w q‖ ≤ C i w := by
    unfold G C
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    exact integral_mono_ae (hi i v hs w q hq).norm ((hE i).mul_const _)
      (ringTime_ae.mono fun t ht => ringDerivativeImage_bound i θ l v δ h w q t hδ hl hs hq.1 hq.2 ht)
  have hGDer (q : ResolvedPair) (hq : δ ≤ massSquaredMix q ∧ q.2 ∈ Ioo (0:ℝ) 1)
      (v : ℝ) (hs : v ∈ s) (w : ℤ) : HasDerivAt (fun y => G j y w q) (G (j+1) v w q) v := by
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=s)
      (bound:=fun t => E (j+1) t*B w) (Ioi_mem_nhds hs)
      (Eventually.of_forall fun y => hm j y w q) (hi j v hs w q hq)
      (hm (j+1) v w q)
      (ringTime_ae.mono fun t ht y hy => ringDerivativeImage_bound (j+1) θ l y δ h w q t hδ hl hy hq.1 hq.2 ht)
      ((hE (j+1)).mul_const _)
      (Eventually.of_forall fun t y _ => ringDerivativeImage_deriv j θ l y h w q t)).2
  have hGI (i : ℕ) (v : ℝ) (hs : v ∈ s) (w : ℤ) : Integrable (G i v w) μ :=
    (integrable_const (C i w)).mono' (hGm i v w) (hv.mono fun q hq => hGBound i v hs w q hq)
  have hVDer (w : ℤ) (v : ℝ) (hs : v ∈ s) :
      HasDerivAt (fun y => V j y w) (V (j+1) v w) v := by
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=s)
      (bound:=fun _ => C (j+1) w) (Ioi_mem_nhds hs)
      (Eventually.of_forall fun y => hGm j y w) (hGI j v hs w) (hGm (j+1) v w)
      (hv.mono fun q hq y hy => hGBound (j+1) y hy w q hq)
      (integrable_const _) (hv.mono fun q hq y hy => hGDer q hq y hy w)).2
  let D := fun i w => (μ.real univ)*C i w
  have hDS (i : ℕ) : Summable (D i) :=
    ((windingEnvelope_summable P l hl).mul_left _).mul_left _
  have hVB (i : ℕ) (v : ℝ) (hs : v ∈ s) (w : ℤ) : ‖V i v w‖ ≤ D i w := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae (hGI i v hs w).norm (integrable_const _)
      (hv.mono fun q hq => hGBound i v hs w q hq)).trans_eq ?_
    simp [D,C]
  have hzero : (0:ℝ) ∈ s := neg_lt_zero.mpr (by positivity : 0 < δ/2)
  have hS₀ : Summable (V j 0) :=
    (hDS j).of_norm_bounded (fun w => hVB j 0 hzero w)
  exact hasDerivAt_tsum_of_isPreconnected (hDS (j+1)) isOpen_Ioi (convex_Ioi (-(δ/2))).isPreconnected
    hVDer (fun w v hv => hVB (j+1) v hv w) hzero hS₀ hz

#print axioms ring_loaded_derivative_step
end SAQG.Full.Dynamics
