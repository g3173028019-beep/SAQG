import Dynamics.RingSeamCurvature
import Dynamics.RingWeakQuartet
import Mathlib.Analysis.Normed.Group.Tannery

/-! Dependence of the same seam derivatives on proper time response,
uniformly for lengths above a strictly positive cutoff. The norm on the
input varies only the measured heat law (not the seam weights). -/
noncomputable section
open Set Filter MeasureTheory SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics

private theorem moment_damped_bound (k r : ℝ) (hr : 0 ≤ r) :
    |seamLogMoment k r| * Real.exp (-3*r/4) ≤ 80 := by
  have ht := mul_le_mul_of_nonneg_right
    (show r/4 ≤ Real.exp (r/4) by linarith [Real.add_one_le_exp (r/4)])
    (Real.exp_pos (-r/4)).le
  rw [← Real.exp_add,show r/4 + -r/4=0 by ring,Real.exp_zero] at ht
  have hA : r*Real.exp (-r/4) ≤ 4 := by linarith
  have hB : r^2*Real.exp (-r/2) ≤ 16 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ r*Real.exp (-r/4) by positivity) hA 2
    rw [mul_pow,← Real.exp_natCast_mul,show ((2:ℕ):ℝ) * (-r/4) = -r/2 by norm_num; ring] at hh
    norm_num at hh ⊢
    exact hh
  have hM : |seamLogMoment k r| ≤ 4*(r^2+r) := by
    unfold seamLogMoment
    split_ifs
    · rw [abs_of_nonpos (show -2*r≤0 by linarith)]
      nlinarith [sq_nonneg r]
    · rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*r by positivity)]
      have hh : |r-1| ≤ r+1 := by rw [abs_le]; constructor <;> linarith
      calc
        _ ≤ (4*r)*(r+1) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by ring
  calc
    _ ≤ 4*(r^2+r)*Real.exp (-r/2) :=
      mul_le_mul hM (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
    _ = 4*(r^2*Real.exp (-r/2)+r*Real.exp (-r/2)) := by ring
    _ ≤ _ := by
      have h := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (show -r/2 ≤ -r/4 by linarith)) hr).trans hA
      linarith

private theorem seamWeight_abs (w : ℤ) : ‖seamWindingWeight w‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le,seamWindingWeight]
  have h := abs_le.1 (Real.abs_cos_le_one ((w:ℝ)*Real.pi))
  constructor <;> linarith [h.1,h.2]

private theorem damped_body_bound (P : PositiveRingHeat) (k : ℝ) (w : ℤ) (L l t : ℝ)
    (hL : 0 < L) (hl : L/2 < l) (ht : 0 < t) :
    ‖seamLogBody P k w l t‖ ≤ 80*(ringHeatEnvelope P t*windingEnvelope P (L/2) w) := by
  have hr : 0 ≤ ringRadius w l t := by unfold ringRadius; positivity
  have hhalf : ringRadius w (l/2) t = ringRadius w l t/4 := by unfold ringRadius; ring
  have he : -ringRadius w l t = (-3*ringRadius w l t/4) - ringRadius w (l/2) t := by
    rw [hhalf]; ring
  have hnorm : ‖ringImageBody P w l t‖ =
      Real.exp (-3*ringRadius w l t/4)*‖ringImageBody P w (l/2) t‖ := by
    unfold ringImageBody
    rw [he,sub_eq_add_neg,Real.exp_add]
    simp only [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    ring
  unfold seamLogBody
  rw [norm_mul,hnorm,← mul_assoc,Real.norm_eq_abs]
  exact mul_le_mul (moment_damped_bound _ _ hr)
    (ringImageBody_bound P w (L/2) (l/2) t ht (by positivity) (by linarith))
    (norm_nonneg _) (by norm_num)

private theorem damped_body_measurable (P : PositiveRingHeat) (k : ℝ) (w : ℤ) (l : ℝ) :
    Measurable (seamLogBody P k w l) := by
  have h := ringImageBody_measurable P w l
  unfold seamLogBody seamLogMoment
  split_ifs <;> unfold ringRadius <;> fun_prop

private theorem damped_body_integrable (P : PositiveRingHeat) (k : ℝ) (w : ℤ)
    (l : ℝ) (hl : 0 < l) : Integrable (seamLogBody P k w l) ringTime := by
  refine (((ringHeatEnvelope_int P).mul_const (windingEnvelope P (l/2) w)).const_mul 80).mono'
    (damped_body_measurable P k w l).aestronglyMeasurable ?_
  filter_upwards [ringTime_ae] with t ht
  exact damped_body_bound P k w l l t hl (by linarith) ht

private theorem damped_image_bound (P : PositiveRingHeat) (k : ℝ) (w : ℤ)
    (L l : ℝ) (hL : 0 < L) (hl : L/2 < l) :
    ‖seamLogImage P k w l‖ ≤ (80*(2*P.amplitude/P.gap))*windingEnvelope P (L/2) w := by
  have hIl : Integrable (seamLogBody P k w l) ringTime :=
    damped_body_integrable P k w l (by linarith)
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ t, 80*(ringHeatEnvelope P t*windingEnvelope P (L/2) w) ∂ringTime := by
      refine integral_mono_ae hIl.norm (((ringHeatEnvelope_int P).mul_const _).const_mul _) ?_
      filter_upwards [ringTime_ae] with t ht
      exact damped_body_bound P k w L l t hL hl ht
    _ = _ := by rw [integral_const_mul,integral_mul_const,ringHeatEnvelope_integral,mul_assoc]

theorem seamLogDifferential_continuousAt (P : PositiveRingHeat) (k l : ℝ) (hl : 0 < l) :
    ContinuousAt (seamLogDifferential P k) l := by
  have hs := (windingEnvelope_summable P (l/2) (by positivity)).mul_left
    (80*(2*P.amplitude/P.gap))
  have H := tendsto_tsum_of_dominated_convergence (𝓕:=𝓝 l)
    (f:=fun u (w : ℤ) => seamWindingWeight w*seamLogImage P k w u)
    (g:=fun w => seamWindingWeight w*seamLogImage P k w l) hs
    (by
      intro w
      apply Tendsto.const_mul
      refine tendsto_integral_filter_of_dominated_convergence
        (μ:=ringTime) (l:=𝓝 l) (fun t => 80*(ringHeatEnvelope P t*windingEnvelope P (l/2) w))
        (Eventually.of_forall fun u => (damped_body_measurable P k w u).aestronglyMeasurable)
        ?_ (((ringHeatEnvelope_int P).mul_const _).const_mul 80) ?_
      · filter_upwards [Ioi_mem_nhds (show l/2 < l by linarith)] with u hu
        filter_upwards [ringTime_ae] with t ht
        exact damped_body_bound P k w l u t hl hu ht
      · exact Eventually.of_forall fun t => by
          have hc : Continuous (fun u => seamLogBody P k w u t) := by
            unfold seamLogBody seamLogMoment
            split_ifs <;> unfold ringImageBody ringRadius <;> fun_prop
          exact hc.continuousAt.tendsto)
    (by
      filter_upwards [Ioi_mem_nhds (show l/2 < l by linarith)] with u hu
      intro w
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (seamWeight_abs w)).trans
        (damped_image_bound P k w l u hl hu)))
  exact (H.const_mul _)

def seamHeatDistanceBound (P Q : PositiveRingHeat) (δ ε : ℝ) : Prop :=
  ∀ t > 0, ‖P.H t-Q.H t‖ ≤ ε*Real.exp (-δ*t)

def seamHeatStabilityConstant (δ : ℝ) (hδ : 0 < δ) (L : ℝ) : ℝ :=
  (8*Real.pi)⁻¹ * ((80*(2/δ))*∑' w : ℤ, windingEnvelope (pointRingHeat δ δ hδ le_rfl) (L/2) w)

theorem seamHeatStabilityConstant_nonneg (δ : ℝ) (hδ : 0 < δ) (L : ℝ) :
    0 ≤ seamHeatStabilityConstant δ hδ L := by
  unfold seamHeatStabilityConstant
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (tsum_nonneg (fun w => (Real.exp_pos _).le)))

theorem seamLogDifferential_perturbation (P Q : PositiveRingHeat) (δ ε k L l : ℝ)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hL : 0 < L) (hl : L/2 < l)
    (hPQ : seamHeatDistanceBound P Q δ ε) :
    ‖seamLogDifferential P k l-seamLogDifferential Q k l‖ ≤
      ε*seamHeatStabilityConstant δ hδ L := by
  have hl' : 0 < l := by linarith
  let A := pointRingHeat δ δ hδ le_rfl
  let h := fun (w : ℤ) => seamWindingWeight w*(seamLogImage P k w l-seamLogImage Q k w l)
  have hi (w : ℤ) : ‖seamLogImage P k w l-seamLogImage Q k w l‖ ≤
      (ε*(80*(2/δ)))*windingEnvelope A (L/2) w := by
    let G := fun t => seamLogBody P k w l t-seamLogBody Q k w l t
    have hgI : Integrable G ringTime :=
      (damped_body_integrable P k w l hl').sub (damped_body_integrable Q k w l hl')
    have hb (t : ℝ) (ht : 0 < t) : ‖G t‖ ≤ ε*‖seamLogBody A k w l t‖ := by
      unfold G seamLogBody ringImageBody
      rw [← mul_sub,← sub_mul,norm_mul,norm_mul,norm_mul,norm_mul]
      have H' := mul_le_mul_of_nonneg_left (hPQ t ht) (norm_nonneg (seamLogMoment k (ringRadius w l t)))
      have H'' := mul_le_mul_of_nonneg_right H' (norm_nonneg (Real.exp (-ringRadius w l t)))
      simpa only [A,pointRingHeat,Real.norm_of_nonneg (Real.exp_pos _).le,mul_left_comm,mul_assoc] using H''
    unfold seamLogImage
    rw [← integral_sub (damped_body_integrable P k w l hl') (damped_body_integrable Q k w l hl')]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ t, ε*(80*(ringHeatEnvelope A t*windingEnvelope A (L/2) w)) ∂ringTime := by
        refine integral_mono_ae hgI.norm
          ((((ringHeatEnvelope_int A).mul_const _).const_mul 80).const_mul ε) ?_
        filter_upwards [ringTime_ae] with t ht
        exact (hb t ht).trans (mul_le_mul_of_nonneg_left (damped_body_bound A k w L l t hL hl ht) hε)
      _ = _ := by
        rw [integral_const_mul,integral_const_mul,integral_mul_const,ringHeatEnvelope_integral]
        unfold A pointRingHeat
        dsimp only
        ring
  have hn (w : ℤ) : ‖h w‖ ≤ (ε*(80*(2/δ)))*windingEnvelope A (L/2) w :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (seamWeight_abs w)).trans (hi w))
  have hs := (windingEnvelope_summable A (L/2) (by positivity)).mul_left (ε*(80*(2/δ)))
  have hb (B : PositiveRingHeat) : Summable (fun w : ℤ => seamWindingWeight w*seamLogImage B k w l) := by
    refine ((windingEnvelope_summable B (L/2) (by positivity)).mul_left
      (80*(2*B.amplitude/B.gap))).of_norm_bounded (fun w => ?_)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (seamWeight_abs w)).trans
      (damped_image_bound B k w L l hL hl))
  have he : seamLogDifferential P k l-seamLogDifferential Q k l = (8*Real.pi)⁻¹*∑' w, h w := by
    unfold seamLogDifferential
    rw [← mul_sub,← (hb P).tsum_sub (hb Q)]
    congr 1
    exact tsum_congr (fun _ => by unfold h; ring)
  rw [he,norm_mul,Real.norm_of_nonneg (by positivity)]
  have H' := (norm_tsum_le_tsum_norm (hs.of_norm_bounded (by simpa only [norm_norm] using hn))).trans
    ((hs.of_norm_bounded (by simpa only [norm_norm] using hn)).tsum_le_tsum hn hs)
  rw [tsum_mul_left] at H'
  calc
    _ ≤ (8*Real.pi)⁻¹ * ((ε*(80*(2/δ)))*∑' w : ℤ, windingEnvelope A (L/2) w) :=
      mul_le_mul_of_nonneg_left H' (by positivity)
    _ = _ := by unfold seamHeatStabilityConstant A; ring

#print axioms seamLogDifferential_continuousAt
#print axioms seamLogDifferential_perturbation
end SAQG.Full.Dynamics
