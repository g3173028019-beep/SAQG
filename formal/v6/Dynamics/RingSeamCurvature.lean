import Dynamics.RingSeamMinimum
import Dynamics.RingTraceExposure

/-! Source `len:curvature`: the full differentiated winding sum of the
same four loaded, measured traces, with one fixed material quartet.
The quadratic moment at stationarity is a *signed* winding moment. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics

def seamLogLength (l₀ u : ℝ) : ℝ := l₀ * Real.exp u

def seamLogMoment (k r : ℝ) : ℝ :=
  if k = 1 then -2*r else 4*r*(r-1)

def seamLogBody (P : PositiveRingHeat) (k : ℝ) (w : ℤ) (l t : ℝ) : ℝ :=
  seamLogMoment k (ringRadius w l t) * ringImageBody P w l t

def seamLogImage (P : PositiveRingHeat) (k : ℝ) (w : ℤ) (l : ℝ) : ℝ :=
  ∫ t, seamLogBody P k w l t ∂ringTime

private theorem seamWeight_norm (w : ℤ) : ‖seamWindingWeight w‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le]
  have h := Real.abs_cos_le_one ((w:ℝ)*Real.pi)
  rw [abs_le] at h
  unfold seamWindingWeight
  constructor <;> linarith [h.1,h.2]

private theorem ringRadius_half_length (w : ℤ) (l t : ℝ) :
    ringRadius w (l/2) t = ringRadius w l t/4 := by
  unfold ringRadius
  ring

private theorem seamLog_polynomial_bound (k r : ℝ) (hr : 0 ≤ r) :
    |seamLogMoment k r| * Real.exp (-3*r/4) ≤ 80 := by
  have he : r/4 ≤ Real.exp (r/4) := by linarith [Real.add_one_le_exp (r/4)]
  have hprod := mul_le_mul_of_nonneg_right he (Real.exp_pos (-r/4)).le
  rw [← Real.exp_add,show r/4 + -r/4=0 by ring,Real.exp_zero] at hprod
  have hA : r*Real.exp (-r/4) ≤ 4 := by linarith
  have hp : 0 ≤ r*Real.exp (-r/4) := by positivity
  have hB : r^2*Real.exp (-r/2) ≤ 16 := by
    have hC := mul_le_mul hA hA hp (by norm_num : (0:ℝ) ≤ 4)
    rwa [show (r*Real.exp (-r/4))*(r*Real.exp (-r/4)) =
      r^2*Real.exp (-r/2) by rw [show -r/2=(-r/4)+(-r/4) by ring,Real.exp_add]; ring,
      show (4:ℝ)*4=16 by norm_num] at hC
  have hrough : |seamLogMoment k r| ≤ 4*(r^2+r) := by
    unfold seamLogMoment
    split_ifs
    · rw [abs_of_nonpos (by linarith : -2*r ≤ 0)]
      nlinarith [sq_nonneg r]
    · have h : |r-1| ≤ r+1 := by rw [abs_le]; constructor <;> linarith
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*r)]
      calc
        _ ≤ (4*r)*(r+1) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
  calc
    _ ≤ 4*(r^2+r) * Real.exp (-r/2) :=
      mul_le_mul hrough (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
        (by positivity)
    _ = 4*(r^2*Real.exp (-r/2)+r*Real.exp (-r/2)) := by ring
    _ ≤ _ := by
      have hC := (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (show -r/2 ≤ -r/4 by linarith)) hr).trans hA
      linarith

private theorem seamLogBody_bound (P : PositiveRingHeat) (k : ℝ) (w : ℤ)
    (L l t : ℝ) (ht : 0 < t) (hL : 0 < L) (hl : L/2 < l) :
    ‖seamLogBody P k w l t‖ ≤ 80*(ringHeatEnvelope P t*windingEnvelope P (L/2) w) := by
  have hr : 0 ≤ ringRadius w l t := by unfold ringRadius; positivity
  unfold seamLogBody
  rw [norm_mul,Real.norm_eq_abs]
  have h :
      ‖ringImageBody P w l t‖ =
      Real.exp (-3*ringRadius w l t/4)*‖ringImageBody P w (l/2) t‖ := by
    unfold ringImageBody
    rw [ringRadius_half_length]
    simp only [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [show -ringRadius w l t = (-3*ringRadius w l t/4)+(- (ringRadius w l t/4)) by ring,
      Real.exp_add]
    ring
  rw [h,← mul_assoc]
  exact mul_le_mul (seamLog_polynomial_bound k (ringRadius w l t) hr)
    (ringImageBody_bound P w (L/2) (l/2) t ht (by linarith) (by linarith))
    (norm_nonneg _) (by norm_num)

private theorem seamLogBody_measurable (P : PositiveRingHeat) (k : ℝ) (w : ℤ) (l : ℝ) :
    Measurable (seamLogBody P k w l) := by
  have h := ringImageBody_measurable P w l
  unfold seamLogBody seamLogMoment
  split_ifs <;> unfold ringRadius <;> fun_prop

private theorem seamLogBody_integrable (P : PositiveRingHeat) (k : ℝ) (w : ℤ)
    (l : ℝ) (hl : 0 < l) : Integrable (seamLogBody P k w l) ringTime := by
  refine (((ringHeatEnvelope_int P).mul_const (windingEnvelope P (l/2) w)).const_mul 80).mono'
    (seamLogBody_measurable P k w l).aestronglyMeasurable ?_
  filter_upwards [ringTime_ae] with t ht
  exact seamLogBody_bound P k w l l t ht hl (by linarith)

private theorem seamLength_near (l₀ u₀ u : ℝ) (hl₀ : 0 < l₀)
    (hu : u ∈ Ioi (u₀-Real.log 2)) : seamLogLength l₀ u₀ / 2 < seamLogLength l₀ u := by
  have he : Real.exp (u₀-Real.log 2) < Real.exp u := Real.exp_lt_exp.2 hu
  rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
  unfold seamLogLength
  linarith [mul_lt_mul_of_pos_left he hl₀]

private theorem seamRadius_hasDeriv (w : ℤ) (t l₀ u : ℝ) :
    HasDerivAt (fun v => ringRadius w (seamLogLength l₀ v) t)
      (2*ringRadius w (seamLogLength l₀ u) t) u := by
  unfold ringRadius seamLogLength
  convert ((((Real.hasDerivAt_exp u).const_mul l₀).const_mul (w:ℝ)).pow 2).div_const
    (4*t) using 1
  ring

private theorem seamLogBody_zero_hasDeriv (P : PositiveRingHeat) (w : ℤ) (l₀ t u : ℝ) :
    HasDerivAt (fun v => ringImageBody P w (seamLogLength l₀ v) t)
      (seamLogBody P 1 w (seamLogLength l₀ u) t) u := by
  have H := (seamRadius_hasDeriv w t l₀ u).neg.exp.const_mul (P.H t)
  convert H using 1
  · rfl
  · simp [seamLogBody,seamLogMoment,ringImageBody]
    ring

private theorem seamLogBody_one_hasDeriv (P : PositiveRingHeat) (w : ℤ) (l₀ t u : ℝ) :
    HasDerivAt (fun v => seamLogBody P 1 w (seamLogLength l₀ v) t)
      (seamLogBody P 2 w (seamLogLength l₀ u) t) u := by
  have H := ((seamRadius_hasDeriv w t l₀ u).const_mul (-2)).mul
    (seamLogBody_zero_hasDeriv P w l₀ t u)
  convert H using 1
  · funext v
    simp [seamLogBody,seamLogMoment]
  · simp only [seamLogBody,seamLogMoment,ite_true,show (2:ℝ) ≠ 1 by norm_num,ite_false]
    ring

private theorem seamLog_integral_hasDeriv (P : PositiveRingHeat) (w : ℤ)
    (l₀ u₀ k : ℝ) (hl₀ : 0 < l₀) (hk : k = 0 ∨ k = 1) :
    HasDerivAt (fun v => if k=0 then ringImage P w (seamLogLength l₀ v)
                        else seamLogImage P 1 w (seamLogLength l₀ v))
      (seamLogImage P (k+1) w (seamLogLength l₀ u₀)) u₀ := by
  let L := seamLogLength l₀ u₀
  let F := fun u t => if k=0 then ringImageBody P w (seamLogLength l₀ u) t
                   else seamLogBody P 1 w (seamLogLength l₀ u) t
  have hL : 0 < L := by unfold L seamLogLength; positivity
  have hm (u : ℝ) : Measurable (F u) := by
    unfold F
    split_ifs
    · exact ringImageBody_measurable P w _
    · exact seamLogBody_measurable P 1 w _
  have hI : Integrable (F u₀) ringTime := by
    unfold F
    split_ifs
    · exact ringImageBody_integrable P w L hL
    · exact seamLogBody_integrable P 1 w L hL
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=ringTime) (F:=F) (F':=fun u => seamLogBody P (k+1) w (seamLogLength l₀ u))
    (s:=Ioi (u₀-Real.log 2))
    (bound:=fun t => 80*(ringHeatEnvelope P t*windingEnvelope P (L/2) w))
    (Ioi_mem_nhds (by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]))
    (Eventually.of_forall fun u => (hm u).aestronglyMeasurable)
    hI (seamLogBody_measurable P (k+1) w L).aestronglyMeasurable
    (by
      filter_upwards [ringTime_ae] with t ht
      exact fun u hu => seamLogBody_bound P (k+1) w L _ t ht hL (seamLength_near l₀ u₀ u hl₀ hu))
    (((ringHeatEnvelope_int P).mul_const _).const_mul 80)
    (by
      filter_upwards with t
      intro u _
      rcases hk with rfl | rfl
      · simpa only [F,ite_true,zero_add] using seamLogBody_zero_hasDeriv P w l₀ t u
      · simpa only [F,one_ne_zero,ite_false,show (1:ℝ)+1 = 2 by norm_num] using seamLogBody_one_hasDeriv P w l₀ t u)).2
  convert H using 1
  · funext v
    unfold F ringImage seamLogImage
    split_ifs <;> rfl
  · rfl

private theorem seamLog_integral_norm_bound (P : PositiveRingHeat) (k : ℝ) (w : ℤ)
    (L l : ℝ) (hL : 0 < L) (hl : L/2 < l) :
    (∫ t, ‖seamLogBody P k w l t‖ ∂ringTime) ≤
      (80*(2*P.amplitude/P.gap))*windingEnvelope P (L/2) w := by
  have hpos : 0 < l := by linarith
  calc
    _ ≤ ∫ t, 80*(ringHeatEnvelope P t*windingEnvelope P (L/2) w) ∂ringTime := by
      refine integral_mono_ae (seamLogBody_integrable P k w l hpos).norm
        (((ringHeatEnvelope_int P).mul_const _).const_mul 80) ?_
      filter_upwards [ringTime_ae] with t ht
      exact seamLogBody_bound P k w L l t ht hL hl
    _ = _ := by rw [integral_const_mul,integral_mul_const,ringHeatEnvelope_integral,mul_assoc]

private theorem seamLog_wrapped_summable (P : PositiveRingHeat) (k l : ℝ) (hl : 0 < l) :
    Summable (fun w : ℤ => seamWindingWeight w * seamLogImage P k w l) := by
  refine ((windingEnvelope_summable P (l/2) (by positivity)).mul_left
    (80*(2*P.amplitude/P.gap))).of_norm_bounded ?_
  intro w
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (seamWeight_norm w)).trans
    ((norm_integral_le_integral_norm _).trans
      (seamLog_integral_norm_bound P k w l l hl (by linarith))))

private theorem seamLog_sum_hasDeriv (P : PositiveRingHeat) (l₀ u₀ k : ℝ)
    (hl₀ : 0 < l₀) (hk : k=0 ∨ k=1) :
    HasDerivAt (fun u => ∑' w : ℤ, seamWindingWeight w *
          (if k=0 then ringImage P w (seamLogLength l₀ u)
                  else seamLogImage P 1 w (seamLogLength l₀ u)))
      (∑' w : ℤ, seamWindingWeight w *
          seamLogImage P (k+1) w (seamLogLength l₀ u₀)) u₀ := by
  let L := seamLogLength l₀ u₀
  have hL : 0 < L := by unfold L seamLogLength; positivity
  have hu₀ : u₀ ∈ Ioi (u₀-Real.log 2) := by
    change u₀-Real.log 2 < u₀
    linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have hs := (windingEnvelope_summable P (L/2) (by positivity)).mul_left (80*(2*P.amplitude/P.gap))
  refine hasDerivAt_tsum_of_isPreconnected
    (g:=fun (w : ℤ) u => seamWindingWeight w *
      (if k=0 then ringImage P w (seamLogLength l₀ u) else seamLogImage P 1 w (seamLogLength l₀ u)))
    (g':=fun (w : ℤ) u => seamWindingWeight w * seamLogImage P (k+1) w (seamLogLength l₀ u))
    (t:=Ioi (u₀-Real.log 2)) hs isOpen_Ioi isPreconnected_Ioi
    (fun w u _ => (seamLog_integral_hasDeriv P w l₀ u k hl₀ hk).const_mul _) ?_ hu₀ ?_ hu₀
  · intro w u hu
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (seamWeight_norm w)).trans
      ((norm_integral_le_integral_norm _).trans
        (seamLog_integral_norm_bound P (k+1) w L _ hL (seamLength_near l₀ u₀ u hl₀ hu))))
  · rcases hk with rfl | rfl
    · simp only [ite_true]
      refine ((windingEnvelope_summable P L hL).mul_left (2*P.amplitude/P.gap)).of_norm_bounded ?_
      intro w
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (seamWeight_norm w)).trans
        (ringImage_norm_le P w L L hL (by linarith)))
    · simpa only [one_ne_zero,ite_false] using seamLog_wrapped_summable P 1 L hL

def seamLogDensity (P : PositiveRingHeat) (l₀ u : ℝ) : ℝ :=
  seamMeanDensity P (seamLogLength l₀ u)

def seamLogDifferential (P : PositiveRingHeat) (k l : ℝ) : ℝ :=
  (8*Real.pi)⁻¹ * ∑' w : ℤ, seamWindingWeight w * seamLogImage P k w l

theorem seamLogDensity_hasDeriv (P : PositiveRingHeat) (l₀ u : ℝ) (hl₀ : 0 < l₀) :
    HasDerivAt (seamLogDensity P l₀) (seamLogDifferential P 1 (seamLogLength l₀ u)) u := by
  have H := (seamLog_sum_hasDeriv P l₀ u 0 hl₀ (.inl rfl)).const_mul ((8*Real.pi)⁻¹)
  simp only [ite_true,zero_add] at H
  convert H using 1
  · funext v
    exact seamMeanDensity_images P _ (by unfold seamLogLength; positivity)
  · rfl

theorem seamLogDensity_hasSecondDeriv (P : PositiveRingHeat) (l₀ u : ℝ) (hl₀ : 0 < l₀) :
    HasDerivAt (deriv (seamLogDensity P l₀)) (seamLogDifferential P 2 (seamLogLength l₀ u)) u := by
  have H := (seamLog_sum_hasDeriv P l₀ u 1 hl₀ (.inr rfl)).const_mul ((8*Real.pi)⁻¹)
  simp only [one_ne_zero,ite_false,show (1:ℝ)+1 = 2 by norm_num] at H
  convert H using 1
  · funext v
    exact (seamLogDensity_hasDeriv P l₀ v hl₀).deriv
  · rfl

theorem seamLogDifferential_integral (P : PositiveRingHeat) (k l : ℝ) (hl : 0 < l) :
    seamLogDifferential P k l = (8*Real.pi)⁻¹ *
      ∫ t, P.H t * (∑' w : ℤ, seamLogMoment k (ringRadius w l t) *
          seamWindingWeight w * Real.exp (-ringRadius w l t)) ∂ringTime := by
  let f := fun (w : ℤ) t => seamWindingWeight w * seamLogBody P k w l t
  have hI (w : ℤ) : Integrable (f w) ringTime :=
    (seamLogBody_integrable P k w l hl).const_mul _
  have hS : Summable (fun w : ℤ => ∫ t, ‖f w t‖ ∂ringTime) := by
    refine ((windingEnvelope_summable P (l/2) (by positivity)).mul_left
      (80*(2*P.amplitude/P.gap))).of_norm_bounded ?_
    intro w
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine (integral_mono_ae (hI w).norm (seamLogBody_integrable P k w l hl).norm ?_).trans
      (seamLog_integral_norm_bound P k w l l hl (by linarith))
    exact Eventually.of_forall (fun t => (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (seamWeight_norm w)))
  have HI := integral_tsum_of_summable_integral_norm hI hS
  unfold seamLogDifferential seamLogImage
  have he (w : ℤ) : seamWindingWeight w *
      (∫ t, seamLogBody P k w l t ∂ringTime) = ∫ t, f w t ∂ringTime := by
    unfold f
    rw [integral_const_mul]
  simp_rw [he]
  rw [HI]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [← tsum_mul_left]
  exact tsum_congr (fun _ => by unfold f seamLogBody ringImageBody; ring)

/-- Exact source `len:curvature`, with `Wₓ` the original four finite trace
combination, not a substituted effective mass. -/
theorem loadedSeam_logCurvature {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (x a b δ l₀ u : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hl₀ : 0 < l₀) :
    let P := loadedAxialHeat S x a b δ ha hb hd hg
    let l := seamLogLength l₀ u
    HasDerivAt (deriv (seamLogDensity P l₀)) ((8*Real.pi)⁻¹ *
      ∫ t, (loadedHeatTrace4 S t x a b/t^2) *
        (∑' w : ℤ, 4*ringRadius w l t*(ringRadius w l t-1) *
          seamWindingWeight w * Real.exp (-ringRadius w l t)) ∂ringTime) u := by
  intro P l
  have H := seamLogDensity_hasSecondDeriv P l₀ u hl₀
  rw [seamLogDifferential_integral P 2 l (by unfold l seamLogLength; positivity)] at H
  convert H using 2
  apply integral_congr_ae
  filter_upwards [ringTime_ae] with t ht
  rw [loadedHeatTrace4_eq_mixed_heat S x a b δ t hx ha.le hb.le ht.le hg]
  have h : t^2*axialHeat S x a b t/t^2 = axialHeat S x a b t := by
    field_simp [ht.ne']
  rw [h]
  simp only [P,loadedAxialHeat,seamLogMoment,show (2:ℝ) ≠ 1 by norm_num,ite_false]

#print axioms seamLogDensity_hasDeriv
#print axioms seamLogDensity_hasSecondDeriv
#print axioms seamLogDifferential_integral
#print axioms loadedSeam_logCurvature
end SAQG.Full.Dynamics
