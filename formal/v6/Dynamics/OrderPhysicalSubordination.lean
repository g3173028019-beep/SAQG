import Dynamics.OrderChartTonelli

/-! Both true fixed-load kernels are images of the very same positive
proper-time law, with different harmonic damping. All swaps are
nonnegative Tonelli transfers; no signed cancellation is used. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

def measuredRadialNu (S : SpectralPort ι) (c z : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, ∫⁻ l, ENNReal.ofReal (((reciprocalMeasuredPort S l+c+parameterFraction u*z)^2)⁻¹)
    ∂ringTime ∂parameterMeasure

def measuredPairChart (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c z : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, ∫⁻ T, measuredTimeWeight S c T *
    actualTwoLegExpectation S hr hs (T*(1-u)) (T*u) (fun q => ENNReal.ofReal (resolvedPairDamping z q))
    ∂ringTime ∂parameterMeasure

def measuredNuChart (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c z : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, ∫⁻ T, measuredTimeWeight S c T *
    actualTwoLegExpectation S hr hs (T*(1-u)) (T*u)
      (fun q => ENNReal.ofReal (compliancePairDamping (T*(1-u)) (T*u) z q))
    ∂ringTime ∂parameterMeasure

def shiftedLegFeynman (S : SpectralPort ι) (c u A B V : ℝ) : ℝ :=
  ((mix u (reciprocalMeasuredPort S A+c) (reciprocalMeasuredPort S B+c)+V)^2)⁻¹

theorem shiftedLegFeynman_joint {E : Type*} [MeasurableSpace E] (μ : Measure E) [SFinite μ]
    (S : SpectralPort ι) (hR : (schurGuideR S).PosDef) (hs : baseVisibleSpread S) (c : ℝ)
    (A B : E → ℝ) (V : ℝ → ℝ) (hc : 0 ≤ c)
    (hA : Measurable A) (hB : Measurable B) (hV : Measurable V)
    (hAB : ∀ᵐ k ∂μ, 0 ≤ A k ∧ 0 ≤ B k)
    (hV₀ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ V u) :
    (∫⁻ k, ∫⁻ u, ENNReal.ofReal (shiftedLegFeynman S c u (A k) (B k) (V u)) ∂parameterMeasure ∂μ) =
      ∫⁻ u, ∫⁻ T, measuredTimeWeight S c T *
        actualTwoLegExpectation S hR hs (T*(1-u)) (T*u) (fun q =>
          ∫⁻ k, ENNReal.ofReal (Real.exp (-T*V u)) * (laplaceFactor (A k) q.1*laplaceFactor (B k) q.2)
          ∂μ) ∂ringTime ∂parameterMeasure := by
  let G := fun p : (E × (ℝ × ℝ)) × (ℝ × ℝ) =>
    ENNReal.ofReal (Real.exp (-p.1.2.2*V p.1.2.1)) *
      (laplaceFactor (A p.1.1) p.2.1 * laplaceFactor (B p.1.1) p.2.2)
  have hG : Measurable G := by unfold G laplaceFactor; fun_prop
  rw [← orderChart_weak_joint_transform μ S hR hs c G hG]
  apply lintegral_congr_ae
  filter_upwards [hAB] with k hk
  apply lintegral_congr_ae
  filter_upwards [parameter_ae] with u hu
  let d := mix u (reciprocalMeasuredPort S (A k)+c) (reciprocalMeasuredPort S (B k)+c)+V u
  have hD : 0 < d := by
    unfold d
    exact add_pos_of_pos_of_nonneg (mix_pos _ _ _ (add_pos_of_pos_of_nonneg (reciprocalMeasuredPort_pos S _ hk.1) hc)
      (add_pos_of_pos_of_nonneg (reciprocalMeasuredPort_pos S _ hk.2) hc) ⟨hu.1.le,hu.2.le⟩) (hV₀ u hu)
  unfold shiftedLegFeynman
  change ENNReal.ofReal ((d^2)⁻¹) = _
  rw [← properTimeTwoLeg_integral d hD]
  apply lintegral_congr_ae
  filter_upwards [ringTime_ae] with T hT
  exact measuredTimeWeight_shifted_chart S hR hs c T u (A k) (B k) (V u) hT.le
    ⟨hu.1.le,hu.2.le⟩ hk.1 hk.2

private theorem expectedTimes_pos (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
    ∀ᵐ q ∂((measuredTimeLaw S hr hs t).prod (measuredTimeLaw S hr hs u)), 0 < q.1 ∧ 0 < q.2 := by
  have hP : MeasurableSet ((Ioi (0:ℝ)).prod (Ioi (0:ℝ))) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  refine (Measure.ae_prod_iff_ae_ae hP).2 ?_
  filter_upwards [(measuredJumpRates S hr hs).timeLaw_lower t] with q hq
  exact ((measuredJumpRates S hr hs).timeLaw_lower u).mono
    (fun _ hp => ⟨ht.trans_le hq,hu.trans_le hp⟩)

theorem measuredRadialNu_eq_chart (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c z : ℝ) (hc : 0 ≤ c) (hz : 0 ≤ z) :
    measuredRadialNu S c z = measuredNuChart S hr hs c z := by
  let V := fun u => parameterFraction u*z
  have hV : Measurable V := by unfold V parameterFraction; fun_prop
  have hV₀ (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : 0 ≤ V u :=
    mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.2 hu.2.le)) hz
  have H := shiftedLegFeynman_joint ringTime S hr hs c (fun x : ℝ => x) (fun x : ℝ => x) V hc
    measurable_id measurable_id hV (ringTime_ae.mono (fun _ h => ⟨h.le,h.le⟩)) hV₀
  have hR : Measurable (fun q : ℝ×ℝ =>
      ENNReal.ofReal (((reciprocalMeasuredPort S q.1+c+V q.2)^2)⁻¹)) := by
    unfold reciprocalMeasuredPort
    simp_rw [S.dynamics_T]
    unfold SpectralPort.T SpectralPort.alpha SpectralPort.beta V parameterFraction
    fun_prop
  have he (l u : ℝ) :
      shiftedLegFeynman S c u l l (V u) = ((reciprocalMeasuredPort S l+c+V u)^2)⁻¹ := by
    unfold shiftedLegFeynman mix
    congr 2
    ring
  simp_rw [he] at H
  unfold measuredRadialNu measuredNuChart
  have hSwap := lintegral_lintegral_swap (μ:=ringTime) (ν:=parameterMeasure)
    (f:=fun l u => ENNReal.ofReal (((reciprocalMeasuredPort S l+c+V u)^2)⁻¹)) hR.aemeasurable
  change (∫⁻ u, ∫⁻ l, ENNReal.ofReal (((reciprocalMeasuredPort S l+c+V u)^2)⁻¹)
    ∂ringTime ∂parameterMeasure) = _
  rw [← hSwap,H]
  apply lintegral_congr_ae
  filter_upwards [parameter_ae] with u hu
  apply lintegral_congr_ae
  filter_upwards [ringTime_ae] with T hT
  congr 1
  unfold actualTwoLegExpectation
  apply lintegral_congr_ae
  have ht : 0 < T*(1-u) := mul_pos hT (sub_pos.2 hu.2)
  have hv : 0 < T*u := mul_pos hT hu.1
  filter_upwards [expectedTimes_pos S hr hs _ _ ht hv] with q hq
  have hi (l : ℝ) :
      ENNReal.ofReal (Real.exp (-T*V u))*(laplaceFactor l q.1*laplaceFactor l q.2) =
        ENNReal.ofReal (Real.exp (-z*harmonicProperTime (T*(1-u)) (T*u)-(q.1+q.2)*l)) := by
    unfold laplaceFactor
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add,← Real.exp_add,chart_harmonic_time T u hT]
    congr 2
    unfold V
    ring
  simp_rw [hi]
  exact complianceTime_radial_lintegral _ _ _ _ _ hq.1 hq.2

private theorem pos_feynman_lintegral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ENNReal.ofReal (a⁻¹*b⁻¹) =
      ∫⁻ u, ENNReal.ofReal (((mix u a b)^2)⁻¹) ∂parameterMeasure := by
  let F := fun u : ℝ => ((mix u a b)^2)⁻¹
  have hc : Continuous (fun u : ℝ => mix u a b) := by unfold mix; fun_prop
  have hC : ContinuousOn F (Icc (0:ℝ) 1) :=
    (hc.continuousOn.pow 2).inv₀ (fun u hu => pow_ne_zero _ (mix_pos a b u ha hb hu).ne')
  have hI : Integrable F parameterMeasure :=
    (hC.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hN : ∀ᵐ u ∂parameterMeasure, 0 ≤ F u :=
    Eventually.of_forall (fun u => inv_nonneg.2 (sq_nonneg _))
  change ENNReal.ofReal (a⁻¹*b⁻¹) = ∫⁻ u, ENNReal.ofReal (F u) ∂parameterMeasure
  rw [← ofReal_integral_eq_lintegral_ofReal hI hN]
  congr 1
  rw [feynman_parameter a b ha hb,intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem measuredPair_plane_lintegral_eq_chart (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c p : ℝ) (hc : 0 ≤ c) :
    (∫⁻ k : ℝ×ℝ, ENNReal.ofReal (compressedPort S.dynamics c (magSq k)*
      compressedPort S.dynamics c (magSq (k.1+p,k.2)))) =
      ENNReal.ofReal Real.pi * measuredPairChart S hR hs c (p^2) := by
  let A := fun k : ℝ×ℝ => magSq k
  let B := fun k : ℝ×ℝ => magSq (k.1+p,k.2)
  have hA : Measurable A := by unfold A magSq; fun_prop
  have hB : Measurable B := by unfold B magSq; fun_prop
  have hAB (k : ℝ×ℝ) : 0 ≤ A k ∧ 0 ≤ B k := by
    unfold A B magSq
    constructor <;> positivity
  have H := shiftedLegFeynman_joint (volume : Measure (ℝ×ℝ)) S hR hs c A B (fun _=>0) hc
    hA hB measurable_const (Eventually.of_forall hAB) (fun _ _=>le_rfl)
  have hi (k : ℝ×ℝ) :
      ENNReal.ofReal (compressedPort S.dynamics c (A k)*compressedPort S.dynamics c (B k)) =
        ∫⁻ u, ENNReal.ofReal (shiftedLegFeynman S c u (A k) (B k) 0) ∂parameterMeasure := by
    rw [compressedPort_inv S.dynamics c _ hc (hAB k).1,compressedPort_inv S.dynamics c _ hc (hAB k).2]
    simpa only [shiftedLegFeynman,add_zero,reciprocalMeasuredPort] using
      pos_feynman_lintegral _ _ (add_pos_of_pos_of_nonneg (reciprocalMeasuredPort_pos S _ (hAB k).1) hc)
        (add_pos_of_pos_of_nonneg (reciprocalMeasuredPort_pos S _ (hAB k).2) hc)
  change (∫⁻ k : ℝ×ℝ, ENNReal.ofReal (compressedPort S.dynamics c (A k)*
    compressedPort S.dynamics c (B k))) = _
  simp_rw [hi]
  rw [H]
  simp only [mul_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul]
  unfold measuredPairChart
  have hp : 0 ≤ Real.pi := Real.pi_pos.le
  have hMeasD : Measurable (fun q : ℝ×ℝ => ENNReal.ofReal (resolvedPairDamping (p^2) q)) := by
    unfold resolvedPairDamping harmonicProperTime
    fun_prop
  have hW : Measurable (fun T : ℝ => measuredTimeWeight S c T) := by
    unfold measuredTimeWeight properTimeTwoLeg
    fun_prop
  have hM : Measurable (fun u : ℝ => ∫⁻ T, measuredTimeWeight S c T *
      actualTwoLegExpectation S hR hs (T*(1-u)) (T*u) (fun q => ENNReal.ofReal (resolvedPairDamping (p^2) q))
      ∂ringTime) := by
    have hJ : Measurable (fun r : ℝ×ℝ => measuredTimeWeight S c r.2 *
        actualTwoLegExpectation S hR hs (r.2*(1-r.1)) (r.2*r.1)
          (fun q => ENNReal.ofReal (resolvedPairDamping (p^2) q))) :=
      (hW.comp measurable_snd).mul (actualTwoLegExpectation_measurable S hR hs
        (fun r : ℝ×ℝ => r.2*(1-r.1)) (fun r => r.2*r.1) (fun r => ENNReal.ofReal (resolvedPairDamping (p^2) r.2))
        (by fun_prop) (by fun_prop) (hMeasD.comp measurable_snd))
    exact hJ.lintegral_prod_right' (ν:=ringTime)
  rw [← lintegral_const_mul _ hM]
  apply lintegral_congr_ae
  filter_upwards [parameter_ae] with u hu
  have hMt : Measurable (fun T : ℝ => measuredTimeWeight S c T *
      actualTwoLegExpectation S hR hs (T*(1-u)) (T*u) (fun q => ENNReal.ofReal (resolvedPairDamping (p^2) q))) :=
    hW.mul (actualTwoLegExpectation_measurable S hR hs (fun T : ℝ => T*(1-u)) (fun T : ℝ => T*u)
      (fun r => ENNReal.ofReal (resolvedPairDamping (p^2) r.2)) (by fun_prop) (by fun_prop)
      (hMeasD.comp measurable_snd))
  rw [← lintegral_const_mul _ hMt]
  apply lintegral_congr_ae
  filter_upwards [ringTime_ae] with T hT
  have h1 : 0 < T*(1-u) := mul_pos hT (sub_pos.2 hu.2)
  have h2 : 0 < T*u := mul_pos hT hu.1
  rw [mul_left_comm]
  unfold actualTwoLegExpectation
  rw [← lintegral_const_mul _ hMeasD]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [expectedTimes_pos S hR hs _ _ h1 h2] with q hq
  have hG (k : ℝ×ℝ) : laplaceFactor (A k) q.1*laplaceFactor (B k) q.2 =
      ENNReal.ofReal (pairLegGaussian q.1 q.2 p k) := by
    unfold laplaceFactor pairLegGaussian A B
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  simp_rw [hG]
  rw [pairLegGaussian_lintegral _ _ _ hq.1 hq.2,ENNReal.ofReal_mul hp]

#print axioms measuredPair_plane_lintegral_eq_chart
#print axioms shiftedLegFeynman_joint
#print axioms measuredRadialNu_eq_chart
end SAQG.Full.Dynamics
