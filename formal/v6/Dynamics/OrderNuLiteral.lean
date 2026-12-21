import Dynamics.OrderPhysicalOrder
import Dynamics.OrderComplianceCalibration

/-! The positive-measure proof's literal ENNReal radial expression is
exactly the source's real Euclidean compliance kernel. The verified
gapped support controls all tails uniformly across nonnegative loads. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

private theorem measuredReciprocal_lower (S : SpectralPort ι) (d l : ℝ)
    (hd : 0 < d) (hl : 0 ≤ l) (hg : ∀ i, d ≤ S.mass i^2) :
    l+d ≤ reciprocalMeasuredPort S l := by
  have H := compressedPort_bound S.dynamics 0 l d le_rfl hl hd (S.dynamics_gap d hg)
  have H₁ : 0 < portResponse S.dynamics l := by simpa [compressedPort] using H.1
  have H₂ : portResponse S.dynamics l ≤ (l+d)⁻¹ := by simpa [compressedPort] using H.2
  simpa [reciprocalMeasuredPort] using inv_anti₀ H₁ H₂

private theorem actualRadialEnvelope (d : ℝ) (hd : 0 < d) :
    Integrable (fun l => ((l+d)^2)⁻¹) ringTime := by
  let f := fun t : ℝ => (t^2)⁻¹
  have Himage : (fun t : ℝ => t+d) '' Ioi 0 = Ioi d := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      change d < x+d
      linarith [show 0 < x from hx]
    · intro ht
      exact ⟨t-d, (sub_pos.2 ht : 0 < t-d), by ring⟩
  have hf : IntegrableOn f (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hd).congr_fun
      (fun t ht => by
        change t ^ (-2:ℝ) = (t^2)⁻¹
        rw [Real.rpow_neg (hd.trans (show d<t from ht)).le,Real.rpow_two]) measurableSet_Ioi
  have hD (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun t : ℝ => t+d) 1 (Ioi 0) t := by
    simpa using ((hasDerivAt_id t).add_const d).hasDerivWithinAt
  have HI := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hD
    (add_left_injective d).injOn f).1 (Himage.symm ▸ hf)
  change IntegrableOn (fun t => ((t+d)^2)⁻¹) (Ioi (0:ℝ))
  simpa [f] using HI

private theorem measuredReciprocal_measurable (S : SpectralPort ι) :
    Measurable (reciprocalMeasuredPort S) := by
  unfold reciprocalMeasuredPort
  simp_rw [S.dynamics_T]
  unfold SpectralPort.T SpectralPort.alpha SpectralPort.beta
  fun_prop

theorem measuredRadialNu_eq_literal_real (S : SpectralPort ι) (c δ z : ℝ)
    (hd : 0 < δ) (hc : 0 ≤ c) (hz : 0 ≤ z) (hg : ∀ i, δ ≤ S.mass i^2) :
    measuredRadialNu S c z = ENNReal.ofReal (literalComplianceRadial S.dynamics c z) := by
  let F := fun q : ℝ×ℝ => ((reciprocalMeasuredPort S q.2+c+parameterFraction q.1*z)^2)⁻¹
  have hf : Measurable F := by
    have hS : Measurable (reciprocalMeasuredPort S) := measuredReciprocal_measurable S
    unfold F parameterFraction
    fun_prop
  have hBound (u l : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hl : 0 < l) :
      F (u,l) ≤ ((l+δ)^2)⁻¹ := by
    have hV : 0 ≤ parameterFraction u*z :=
      mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.2 hu.2.le)) hz
    have hD := measuredReciprocal_lower S δ l hd hl.le hg
    have hp : 0 < l+δ := by positivity
    exact inv_anti₀ (pow_pos hp 2) (pow_le_pow_left₀ hp.le (by linarith) 2)
  have hN (u l : ℝ) : 0 ≤ F (u,l) := inv_nonneg.2 (sq_nonneg _)
  have hE := actualRadialEnvelope δ hd
  have hI (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : Integrable (fun l => F (u,l)) ringTime := by
    refine hE.mono' (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ringTime_ae] with l hl
    rw [Real.norm_of_nonneg (hN u l)]
    exact hBound u l hu hl
  have hi : Integrable (fun u => ∫ l, F (u,l) ∂ringTime) parameterMeasure := by
    refine (integrable_const (∫ l, ((l+δ)^2)⁻¹ ∂ringTime)).mono'
      hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [parameter_ae] with u hu
    rw [Real.norm_of_nonneg (integral_nonneg (hN u))]
    exact integral_mono_ae (hI u hu) hE (ringTime_ae.mono (fun l hl => hBound u l hu hl))
  have hM : (∫ u, ∫ l, F (u,l) ∂ringTime ∂parameterMeasure) =
      literalComplianceRadial S.dynamics c z := by
    unfold literalComplianceRadial
    apply integral_congr_ae
    filter_upwards with u
    apply integral_congr_ae
    filter_upwards [ringTime_ae] with l hl
    unfold F reciprocalMeasuredPort
    rw [guideF_matches S.dynamics l hl.le]
  change (∫⁻ u, ∫⁻ l, ENNReal.ofReal (F (u,l)) ∂ringTime ∂parameterMeasure) = _
  rw [← hM,ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun u => integral_nonneg (hN u)))]
  apply lintegral_congr_ae
  filter_upwards [parameter_ae] with u hu
  exact (ofReal_integral_eq_lintegral_ofReal (hI u hu) (Eventually.of_forall (hN u))).symm

theorem actualPairResponse_lt_literal_compliance (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c δ z : ℝ) (hc : 0 ≤ c) (hd : 0 < δ) (hz : 0 < z)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    (loadedFixedMeasure S c δ hc hd hg).response z < literalComplianceRadial S.dynamics c z := by
  have h := actualPairResponse_lt_nu S hR hs c δ z hc hd hz hg
  rw [measuredRadialNu_eq_literal_real S c δ z hd hc hz.le hg] at h
  exact lt_of_not_ge (fun H => (not_le_of_gt h) (ENNReal.ofReal_le_ofReal H))

#print axioms measuredRadialNu_eq_literal_real
#print axioms actualPairResponse_lt_literal_compliance
end SAQG.Full.Dynamics
