import Dynamics.RingShiftedAxial
import Dynamics.RingWindingMomentEnvelope

/-! Uncut, absolutely integrable shifted Poisson resummation for the
original atomic pair at one Feynman fraction. -/
noncomputable section
open MeasureTheory Set SAQG.Causal
namespace SAQG.Full.Dynamics.RingBounded

private theorem gaussianInt_shift_summable (d s : ℝ) (hd : 0 < d) :
    Summable (fun n : ℤ => Real.exp (-d*((n:ℝ)+s)^2)) := by
  have hN : Summable (fun n : ℕ => Real.exp (-(d/2)*(n:ℝ)^2)) := by
    apply Real.summable_exp_nat_mul_of_ge (show -(d/2) < 0 by linarith)
    intro n
    cases n with
    | zero => simp
    | succ n =>
      have h : (1:ℝ) ≤ (n.succ:ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg (α:=ℝ) n.succ)]
  have hI : Summable (fun n : ℤ => Real.exp (-(d/2)*(n:ℝ)^2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa only [Int.cast_natCast] using hN,
      by simpa only [Int.cast_neg,Int.cast_natCast,neg_sq] using hN⟩
  apply (hI.mul_left (Real.exp (d*s^2))).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
  intro n
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hd.le (sq_nonneg ((n:ℝ)+2*s))]

def ringPairDirectTime (m θ l u : ℝ) (h n : ℤ) (t : ℝ) : ℝ :=
  ((2/l)*Real.sqrt Real.pi*Real.sqrt t) *
    Real.exp (-t*(m+(ringMomentum θ l n+u*probeMomentum l h)^2))

def ringPairImageTime (m θ l u : ℝ) (h w : ℤ) (t : ℝ) : ℝ :=
  (Real.exp (-m*t)*Real.exp (-ringRadius w l t)) *
    Real.cos ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*u)

private theorem ringPairDirect_summable (m θ l u : ℝ) (h : ℤ) (t : ℝ)
    (hl : 0 < l) (ht : 0 < t) : Summable (fun n => ringPairDirectTime m θ l u h n t) := by
  let d := t*(2*Real.pi/l)^2
  let s := θ/(2*Real.pi)+u*(h:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have H := (gaussianInt_shift_summable d s hd).mul_left
    (((2/l)*Real.sqrt Real.pi*Real.sqrt t)*Real.exp (-t*m))
  convert H using 1
  funext n
  unfold ringPairDirectTime
  have e : -t*(m+(ringMomentum θ l n+u*probeMomentum l h)^2) =
      -t*m + (-d*((n:ℝ)+s)^2) := by
    unfold d s ringMomentum probeMomentum
    field_simp [hl.ne', Real.pi_ne_zero]
    ring
  rw [e,Real.exp_add]
  ring

theorem ringPairTime_pointwise (m θ l u : ℝ) (h : ℤ) (t : ℝ)
    (hl : 0 < l) (ht : 0 < t) :
    (∑' n, ringPairDirectTime m θ l u h n t) = ∑' w, ringPairImageTime m θ l u h w t := by
  have he (n : ℤ) : Real.exp (-t*(m+(ringMomentum θ l n+u*probeMomentum l h)^2)) =
      Real.exp (-m*t)*Real.exp (-t*(ringMomentum θ l n+u*probeMomentum l h)^2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [ringPairDirectTime, he,tsum_mul_left,actual_axial_feynman_theta θ l t u h hl ht]
  have hc : ((2/l)*Real.sqrt Real.pi*Real.sqrt t)*(l/(2*Real.sqrt (Real.pi*t))) = 1 := by
    rw [Real.sqrt_mul Real.pi_pos.le]
    have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    field_simp [hl.ne',hp,hq]
  have reassoc (v : ℝ) : ((2/l)*Real.sqrt Real.pi*Real.sqrt t) *
      (Real.exp (-m*t)*(l/(2*Real.sqrt (Real.pi*t))*v)) =
      (((2/l)*Real.sqrt Real.pi*Real.sqrt t)*(l/(2*Real.sqrt (Real.pi*t)))) *
        (Real.exp (-m*t)*v) := by ring
  rw [reassoc,hc,one_mul]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro w
  unfold ringPairImageTime ringRadius
  ring

theorem ringPairTime_uncut_with_bounds (m θ l u δ : ℝ) (h : ℤ)
    (hδ : 0 < δ) (hm : δ ≤ m) (hl : 0 < l) :
    let P := pointRingHeat δ δ hδ le_rfl
    Summable (fun n => ∫ t, ringPairDirectTime m θ l u h n t ∂ringTime) ∧
    ((∑' n, ∫ t, ringPairDirectTime m θ l u h n t ∂ringTime) ≤
      (∫ t, ringHeatEnvelope P t ∂ringTime)*(∑' w, windingEnvelope P l w)) ∧
    (∀ w, ‖∫ t, ringPairImageTime m θ l u h w t ∂ringTime‖ ≤
      (∫ t, ringHeatEnvelope P t ∂ringTime)*windingEnvelope P l w) ∧
    ((∑' n, ∫ t, ringPairDirectTime m θ l u h n t ∂ringTime) =
      ∑' w, ∫ t, ringPairImageTime m θ l u h w t ∂ringTime) := by
  let P := pointRingHeat δ δ hδ le_rfl
  let B := fun w : ℤ => windingEnvelope P l w
  let E := fun t => ringHeatEnvelope P t
  have hB : Summable B := windingEnvelope_summable P l hl
  have hE : Integrable E ringTime := ringHeatEnvelope_int P
  have hba (w : ℤ) (t : ℝ) (ht : 0 < t) :
      ‖ringPairImageTime m θ l u h w t‖ ≤ E t * B w := by
    have hBod := ringImageBody_bound (pointRingHeat m δ hδ hm) w l l t ht hl (half_lt_self hl)
    unfold ringPairImageTime
    rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
    have H := mul_le_of_le_one_right (norm_nonneg (Real.exp (-m*t)*Real.exp (-ringRadius w l t)))
      (Real.abs_cos_le_one ((w:ℝ)*θ+2*Real.pi*((w*h:ℤ):ℝ)*u))
    exact H.trans (by simpa [P,E,B,pointRingHeat,ringHeatEnvelope,windingEnvelope,ringImageBody] using hBod)
  have hi (w : ℤ) : Integrable (ringPairImageTime m θ l u h w) ringTime := by
    apply (hE.mul_const (B w)).mono'
    · unfold ringPairImageTime ringRadius
      fun_prop
    · exact ringTime_ae.mono fun t ht => hba w t ht
  have hiSum : Summable (fun w => ∫ t, ‖ringPairImageTime m θ l u h w t‖ ∂ringTime) := by
    apply (hB.mul_left (∫ t, E t ∂ringTime)).of_nonneg_of_le
    · intro w
      exact integral_nonneg (fun _ => norm_nonneg _)
    · intro w
      rw [← integral_mul_const]
      exact integral_mono_ae (hi w).norm (hE.mul_const (B w))
        (ringTime_ae.mono fun t ht => hba w t ht)
  let G := fun t => E t * ∑' w, B w
  have hG : Integrable G ringTime := hE.mul_const _
  have hsum (t : ℝ) (ht : 0 < t) :
      (∑' n, ringPairDirectTime m θ l u h n t) ≤ G t := by
    rw [ringPairTime_pointwise m θ l u h t hl ht]
    let A := fun w => ringPairImageTime m θ l u h w t
    have HB := hB.mul_left (E t)
    have HA := HB.of_nonneg_of_le (fun w => norm_nonneg (A w)) (fun w => hba w t ht)
    exact (le_abs_self _).trans ((norm_tsum_le_tsum_norm HA).trans
      ((HA.tsum_le_tsum (fun w => hba w t ht) HB).trans_eq (tsum_mul_left)))
  have hd0 (n : ℤ) (t : ℝ) (ht : 0 < t) : 0 ≤ ringPairDirectTime m θ l u h n t := by
    unfold ringPairDirectTime
    positivity
  have hd (n : ℤ) : Integrable (ringPairDirectTime m θ l u h n) ringTime := by
    apply hG.mono'
    · unfold ringPairDirectTime
      fun_prop
    · filter_upwards [ringTime_ae] with t ht
      rw [Real.norm_of_nonneg (hd0 n t ht)]
      exact ((ringPairDirect_summable m θ l u h t hl ht).le_tsum n
          (fun a _ => hd0 a t ht)).trans (hsum t ht)
  have hdSum : Summable (fun n => ∫ t, ‖ringPairDirectTime m θ l u h n t‖ ∂ringTime) := by
    refine summable_of_sum_le (c:=∫ t, G t ∂ringTime) (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_
    intro s
    rw [← integral_finsetSum s (fun n _ => (hd n).norm)]
    apply integral_mono_ae (integrable_finsetSum s (fun n _ => (hd n).norm)) hG
    filter_upwards [ringTime_ae] with t ht
    simp_rw [Real.norm_of_nonneg (hd0 _ t ht)]
    exact ((ringPairDirect_summable m θ l u h t hl ht).sum_le_tsum s
      (fun n _ => hd0 n t ht)).trans (hsum t ht)
  refine ⟨hdSum.of_norm_bounded (fun n => norm_integral_le_integral_norm _), ?_, ?_, ?_⟩
  · have hsI : Integrable (fun t => ∑' n, ringPairDirectTime m θ l u h n t) ringTime := by
      apply hG.mono'
      · apply Measurable.aestronglyMeasurable
        apply Measurable.tsum
        intro n
        unfold ringPairDirectTime
        fun_prop
      · filter_upwards [ringTime_ae] with t ht
        rw [Real.norm_of_nonneg (tsum_nonneg (fun n => hd0 n t ht))]
        exact hsum t ht
    rw [integral_tsum_of_summable_integral_norm hd hdSum, ← integral_mul_const]
    exact integral_mono_ae hsI hG (ringTime_ae.mono fun t ht => hsum t ht)
  · intro w
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    exact integral_mono_ae (hi w).norm (hE.mul_const (B w))
      (ringTime_ae.mono fun t ht => hba w t ht)
  · rw [integral_tsum_of_summable_integral_norm hd hdSum,
      integral_tsum_of_summable_integral_norm hi hiSum]
    apply integral_congr_ae
    exact ringTime_ae.mono fun t ht => ringPairTime_pointwise m θ l u h t hl ht

theorem ringPairTime_uncut (m θ l u δ : ℝ) (h : ℤ)
    (hδ : 0 < δ) (hm : δ ≤ m) (hl : 0 < l) :
    (∑' n, ∫ t, ringPairDirectTime m θ l u h n t ∂ringTime) =
      ∑' w, ∫ t, ringPairImageTime m θ l u h w t ∂ringTime :=
  (ringPairTime_uncut_with_bounds m θ l u δ h hδ hm hl).2.2.2

#print axioms ringPairTime_pointwise
#print axioms ringPairTime_uncut_with_bounds
#print axioms ringPairTime_uncut
end SAQG.Full.Dynamics.RingBounded
