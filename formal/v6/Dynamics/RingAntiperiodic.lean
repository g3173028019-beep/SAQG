import Dynamics.RingBessel

/-! The K₀ winding sign survives the genuine rectangle of loaded
mass samples. Both exchanges of the infinite image sum with the
finite positive spectral mixture are dominated by its mass floor. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance

private def atomicIntegrand (w : ℤ) (l t y : ℝ) : ℝ :=
  2*ringRadius w l t*(Real.exp (-y*t)*Real.exp (-ringRadius w l t))

private theorem pointPressure_measurable (w : ℤ) (l : ℝ) :
    Measurable (fun y => pointPressure y w l) := by
  have H : StronglyMeasurable (fun q : ℝ×ℝ => atomicIntegrand w l q.2 q.1) := by
    unfold atomicIntegrand ringRadius
    fun_prop
  exact (H.integral_prod_right' (ν:=ringTime)).measurable

set_option maxHeartbeats 600000 in
private theorem atomicIntegrand_norm_bound (δ y l t : ℝ) (w : ℤ)
    (hd : 0 < δ) (hy : δ ≤ y) (hl : 0 < l) (ht : 0 < t) :
    ‖atomicIntegrand w l t y‖ ≤
      l*((8/l)*(ringHeatEnvelope (pointRingHeat δ δ hd le_rfl) t *
        windingEnvelope (pointRingHeat δ δ hd le_rfl) l w)) := by
  let P := pointRingHeat y δ hd hy
  have he : atomicIntegrand w l t y = -l*ringImageRate P w l t := by
    change 2*ringRadius w l t*(Real.exp (-y*t)*Real.exp (-ringRadius w l t)) =
      -l*(-(2*ringRadius w l t/l)*(Real.exp (-y*t)*Real.exp (-ringRadius w l t)))
    field_simp
  rw [he,norm_mul,norm_neg,Real.norm_of_nonneg hl.le]
  have H := mul_le_mul_of_nonneg_left
    (ringImageRate_bound P w l l t ht hl (half_lt_self hl)) hl.le
  simpa only [P,ringHeatEnvelope,windingEnvelope,pointRingHeat,one_mul] using H

private theorem atomicPressure_expectation
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SAQG.Quantum.SpectralPort ι)
    (x a b δ l : ℝ) (w : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hl : 0 < l) :
    ringPressureImage (loadedAxialHeat S x a b δ ha hb hd hg) w l =
      ∫ y, pointPressure y w l ∂axialGapMeasure S x a b := by
  let μ := axialGapMeasure S x a b
  let P := pointRingHeat δ δ hd le_rfl
  let B := fun t => (l*(8/l))*(ringHeatEnvelope P t*windingEnvelope P l w)
  have hB : Integrable B ringTime :=
    ((ringHeatEnvelope_int P).mul_const _).const_mul _
  have hi : Integrable (uncurry (atomicIntegrand w l)) (ringTime.prod μ) := by
    have hb' : Integrable (fun q : ℝ×ℝ => B q.1) (ringTime.prod μ) :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hB).comp_fst μ)
    apply hb'.mono'
    · unfold uncurry atomicIntegrand ringRadius
      fun_prop
    · refine (Measure.ae_prod_iff_ae_ae (by
        unfold uncurry atomicIntegrand B ringRadius ringHeatEnvelope windingEnvelope
        exact measurableSet_le (by fun_prop) (by fun_prop))).2 ?_
      filter_upwards [ringTime_ae] with t ht
      filter_upwards [axialGapMeasure_gap S x a b δ hg] with y hy
      simpa only [uncurry,B,P,mul_assoc] using atomicIntegrand_norm_bound δ y l t w hd hy hl ht
  unfold pointPressure ringPressureImage
  change (∫ t, 2*ringRadius w l t*(axialHeat S x a b t *
         Real.exp (-ringRadius w l t)) ∂ringTime) =
    ∫ y, (∫ t, atomicIntegrand w l t y ∂ringTime) ∂μ
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with t
  unfold axialHeat
  change _ = ∫ y, atomicIntegrand w l t y ∂μ
  simp_rw [atomicIntegrand, integral_const_mul,integral_mul_const]
  have hh : (∫ y, Real.exp (-t*y) ∂μ) = ∫ y, Real.exp (-y*t) ∂μ :=
    integral_congr_ae (ae_of_all _ (fun y => congrArg Real.exp (by ring)))
  change 2*ringRadius w l t*((∫ y, Real.exp (-t*y) ∂μ)*Real.exp (-ringRadius w l t)) = _
  rw [hh]

private theorem pointPressure_norm_bound (δ y l : ℝ) (w : ℤ)
    (hd : 0 < δ) (hy : δ ≤ y) (hl : 0 < l) :
    ‖pointPressure y w l‖ ≤
      (l*((8/l)*(2/δ)))*windingEnvelope (pointRingHeat δ δ hd le_rfl) l w := by
  let P := pointRingHeat y δ hd hy
  change ‖ringPressureImage P w l‖ ≤ _
  rw [ringPressureImage_eq_rate P w l hl,norm_mul,norm_neg,Real.norm_of_nonneg hl.le]
  simpa only [P,pointRingHeat,windingEnvelope, mul_assoc, mul_one] using
    mul_le_mul_of_nonneg_left (ringRate_norm_le P w l l hl (half_lt_self hl)) hl.le

theorem loaded_antiperiodic_nullStress_negative
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SAQG.Quantum.SpectralPort ι)
    (x a b δ l : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hl : 0 < l) :
    ringAxialNullStress (loadedAxialHeat S x a b δ ha hb hd hg) Real.pi l < 0 := by
  let P := pointRingHeat δ δ hd le_rfl
  let μ := axialGapMeasure S x a b
  let f := fun (w : ℤ) (y : ℝ) => Real.cos ((w:ℝ)*Real.pi)*pointPressure y w l
  let B := fun w : ℤ => (l*((8/l)*(2/δ)))*windingEnvelope P l w
  have hB : Summable B := (windingEnvelope_summable P l hl).mul_left _
  have hmeas (w : ℤ) : Measurable (f w) := (pointPressure_measurable w l).const_mul _
  have hbound (w : ℤ) (y : ℝ) (hy : δ ≤ y) : ‖f w y‖ ≤ B w := by
    unfold f
    rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
      (pointPressure_norm_bound δ y l w hd hy hl)
  have hmu : ∀ᵐ y ∂μ, δ ≤ y := axialGapMeasure_gap S x a b δ hg
  have hi (w : ℤ) : Integrable (f w) μ :=
    (integrable_const (B w)).mono' (hmeas w).aestronglyMeasurable
      (hmu.mono fun y hy => hbound w y hy)
  have hS : Summable (fun w : ℤ => ∫ y, ‖f w y‖ ∂μ) := by
    refine (hB.mul_left (μ.real univ)).of_norm_bounded ?_
    intro w
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),← smul_eq_mul,← integral_const]
    exact integral_mono_ae (hi w).norm (integrable_const _) (hmu.mono fun y hy => hbound w y hy)
  have he (w : ℤ) :
      Real.cos ((w:ℝ)*Real.pi)*ringPressureImage (loadedAxialHeat S x a b δ ha hb hd hg) w l =
        ∫ y, f w y ∂μ := by
    unfold f
    rw [integral_const_mul,atomicPressure_expectation S x a b δ l w ha hb hd hg hl]
  rw [ringAxialNullStress_image_sum _ _ l hl]
  simp_rw [he]
  rw [integral_tsum_of_summable_integral_norm hi hS]
  apply mul_neg_of_pos_of_neg (by positivity)
  have hgInt : Integrable (fun y => ∑' w, f w y) μ := by
    refine (integrable_const (∑' w, B w)).mono' (Measurable.tsum hmeas).aestronglyMeasurable ?_
    filter_upwards [hmu] with y hy
    have H := hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => hbound w y hy)
    exact (norm_tsum_le_tsum_norm H).trans (H.tsum_le_tsum (fun w => hbound w y hy) hB)
  have hpos : ∀ᵐ y ∂μ, 0 < -(∑' w, f w y) := by
    filter_upwards [hmu] with y hy
    exact neg_pos.2 (pointPressure_antiperiodic_negative y l (hd.trans_le hy) hl)
  have hs : Function.support (fun y => -(∑' w, f w y)) =ᵐ[μ] univ := by
    filter_upwards [hpos] with y hy
    have hn : (∑' w, f w y) ≠ 0 := (neg_pos.mp hy).ne
    simp [Function.mem_support,hn]
  have hp : 0 < μ univ := by
    unfold μ
    rw [axialGapMeasure_mass,ENNReal.mul_pos_iff]
    exact ⟨ENNReal.ofReal_pos.2 ha,ENNReal.ofReal_pos.2 hb⟩
  have h := (integral_pos_iff_support_of_nonneg_ae (hpos.mono (fun _ hy => hy.le)) hgInt.neg).2
    ((measure_congr hs).symm ▸ hp)
  rwa [integral_neg, neg_pos] at h

#print axioms loaded_antiperiodic_nullStress_negative
end SAQG.Full.Dynamics
