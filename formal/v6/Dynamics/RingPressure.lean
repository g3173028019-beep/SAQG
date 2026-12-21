import Dynamics.RingHeat
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact proper-time image pressure (len:pressure, rev:ringstress).
A positive exponential mass-gap bound controls both ends of the
proper-time integral and the whole differentiated winding series.
The abstract bound is instantiated below by the actual loaded,
pair-interpolated massive support, not a fitted rigid mass. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SAQG.Full.Dynamics

structure PositiveRingHeat where
  H : ℝ → ℝ
  measurable : Measurable H
  amplitude : ℝ
  gap : ℝ
  amplitude_pos : 0 < amplitude
  gap_pos : 0 < gap
  bounds : ∀ t : ℝ, 0 < t → 0 < H t ∧ H t ≤ amplitude*Real.exp (-gap*t)

def ringRadius (w : ℤ) (l t : ℝ) : ℝ := ((w:ℝ)*l)^2/(4*t)
def ringImageBody (P : PositiveRingHeat) (w : ℤ) (l t : ℝ) : ℝ :=
  P.H t*Real.exp (-ringRadius w l t)
def ringImageRate (P : PositiveRingHeat) (w : ℤ) (l t : ℝ) : ℝ :=
  -(2*ringRadius w l t/l)*ringImageBody P w l t

def ringTime : Measure ℝ := volume.restrict (Ioi 0)
def ringImage (P : PositiveRingHeat) (w : ℤ) (l : ℝ) : ℝ :=
  ∫ t, ringImageBody P w l t ∂ringTime
def ringRate (P : PositiveRingHeat) (w : ℤ) (l : ℝ) : ℝ :=
  ∫ t, ringImageRate P w l t ∂ringTime
def ringPressureImage (P : PositiveRingHeat) (w : ℤ) (l : ℝ) : ℝ :=
  ∫ t, 2*ringRadius w l t*ringImageBody P w l t ∂ringTime

def ringHeatEnvelope (P : PositiveRingHeat) (t : ℝ) : ℝ :=
  P.amplitude*Real.exp (-(P.gap/2)*t)
def windingEnvelope (P : PositiveRingHeat) (l : ℝ) (w : ℤ) : ℝ :=
  Real.exp (-(l*Real.sqrt P.gap/4)*|(w:ℝ)|)

theorem ringTime_ae : ∀ᵐ t ∂ringTime, 0 < t :=
  ae_restrict_mem measurableSet_Ioi

theorem ringHeatEnvelope_int (P : PositiveRingHeat) : Integrable (ringHeatEnvelope P) ringTime := by
  exact (integrableOn_exp_mul_Ioi (a:=-(P.gap/2)) (by linarith [P.gap_pos]) 0).const_mul _

theorem ringHeatEnvelope_integral (P : PositiveRingHeat) :
    (∫ t, ringHeatEnvelope P t ∂ringTime) = 2*P.amplitude/P.gap := by
  unfold ringHeatEnvelope ringTime
  rw [integral_const_mul,integral_exp_mul_Ioi (by linarith [P.gap_pos])]
  simp only [mul_zero,Real.exp_zero]
  field_simp

theorem windingEnvelope_summable (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) :
    Summable (windingEnvelope P l) := by
  let d := -(l*Real.sqrt P.gap/4)
  have hd : d < 0 := neg_neg_of_pos (div_pos (mul_pos hl (Real.sqrt_pos.2 P.gap_pos)) (by norm_num))
  have h : Summable (fun n : ℕ => Real.exp (d*(n:ℝ))) :=
    Real.summable_exp_nat_mul_of_ge hd (f:=fun n => (n:ℝ)) (fun _ => le_rfl)
  have hp : (fun n : ℕ => windingEnvelope P l (n:ℤ)) =
      (fun n : ℕ => Real.exp (d*(n:ℝ))) := by
    funext n
    unfold windingEnvelope d
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  have hn : (fun n : ℕ => windingEnvelope P l (-(n:ℤ))) =
      (fun n : ℕ => Real.exp (d*(n:ℝ))) := by
    funext n
    unfold windingEnvelope d
    rw [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨hp.symm ▸ h, hn.symm ▸ h⟩

private theorem ring_split_exponent (P : PositiveRingHeat) (w : ℤ) (L l t : ℝ)
    (ht : 0 < t) (_hL : 0 < L) (hl : L/2 < l) :
    L*Real.sqrt P.gap/4 * |(w:ℝ)| ≤ P.gap*t/2 + ringRadius w l t/2 := by
  have hs := Real.sq_sqrt P.gap_pos.le
  have ha : 0 ≤ |(w:ℝ)| := abs_nonneg _
  have hB : l*Real.sqrt P.gap/2 * |(w:ℝ)| ≤ P.gap*t/2 + ringRadius w l t/2 := by
    have he :
        P.gap*t/2+ringRadius w l t/2 - l*Real.sqrt P.gap/2*|(w:ℝ)| =
        (Real.sqrt P.gap*t-|(w:ℝ)| *l/2)^2/(2*t) := by
      unfold ringRadius
      have hw : |(w:ℝ)|^2 = (w:ℝ)^2 := sq_abs _
      have he : (Real.sqrt P.gap*t - |(w:ℝ)| *l/2)^2 =
        P.gap*t^2 - Real.sqrt P.gap*t*|(w:ℝ)| *l + (w:ℝ)^2*l^2/4 := by
        calc
          _ = (Real.sqrt P.gap)^2*t^2 - Real.sqrt P.gap*t*|(w:ℝ)| *l +
            |(w:ℝ)|^2*l^2/4 := by ring
          _ = _ := by rw [hs,hw]
      rw [he]
      field_simp
      ring
    linarith [he,show 0 ≤ (Real.sqrt P.gap*t-|(w:ℝ)| *l/2)^2/(2*t) by positivity]
  refine le_trans ?_ hB
  have H := mul_nonneg (show 0 ≤ l-L/2 by linarith) (show 0 ≤ Real.sqrt P.gap*|(w:ℝ)| by positivity)
  nlinarith

private theorem ringHalfBody_bound (P : PositiveRingHeat) (w : ℤ) (L l t : ℝ)
    (ht : 0 < t) (hL : 0 < L) (hl : L/2 < l) :
    P.H t*Real.exp (-ringRadius w l t/2) ≤ ringHeatEnvelope P t*windingEnvelope P L w := by
  have h := ring_split_exponent P w L l t ht hL hl
  calc
    _ ≤ (P.amplitude*Real.exp (-P.gap*t))*Real.exp (-ringRadius w l t/2) :=
      mul_le_mul_of_nonneg_right (P.bounds t ht).2 (Real.exp_pos _).le
    _ = P.amplitude*Real.exp (-P.gap*t-ringRadius w l t/2) := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      unfold ringHeatEnvelope windingEnvelope
      rw [mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) P.amplitude_pos.le
      linarith

theorem ringImageBody_bound (P : PositiveRingHeat) (w : ℤ) (L l t : ℝ)
    (ht : 0 < t) (hL : 0 < L) (hl : L/2 < l) :
    ‖ringImageBody P w l t‖ ≤ ringHeatEnvelope P t*windingEnvelope P L w := by
  have hR : 0 ≤ ringRadius w l t := by unfold ringRadius; positivity
  have hH := (P.bounds t ht).1.le
  unfold ringImageBody
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hH (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hH).trans
    (ringHalfBody_bound P w L l t ht hL hl)

theorem ringImageRate_bound (P : PositiveRingHeat) (w : ℤ) (L l t : ℝ)
    (ht : 0 < t) (hL : 0 < L) (hl : L/2 < l) :
    ‖ringImageRate P w l t‖ ≤ (8/L)*(ringHeatEnvelope P t*windingEnvelope P L w) := by
  have hl' : 0 < l := by linarith
  have hR : 0 ≤ ringRadius w l t := by unfold ringRadius; positivity
  have hH := (P.bounds t ht).1.le
  have hone : ringRadius w l t*Real.exp (-ringRadius w l t/2) ≤ 2 := by
    have hi := Real.add_one_le_exp (ringRadius w l t/2)
    have hm := mul_le_mul_of_nonneg_right (show ringRadius w l t/2 ≤ Real.exp (ringRadius w l t/2) by linarith)
      (Real.exp_pos (-ringRadius w l t/2)).le
    rw [← Real.exp_add] at hm
    have hh : ringRadius w l t/2+-ringRadius w l t/2 = 0 := by ring
    rw [hh,Real.exp_zero] at hm
    linarith
  have htwo : 2/l ≤ 4/L := (div_le_div_iff₀ hl' hL).2 (by linarith)
  unfold ringImageRate
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*ringRadius w l t/l),
    abs_of_nonneg (show 0 ≤ ringImageBody P w l t from mul_nonneg hH (Real.exp_pos _).le)]
  calc
    _ = ((2/l)*(ringRadius w l t*Real.exp (-ringRadius w l t/2))) *
      (P.H t*Real.exp (-ringRadius w l t/2)) := by
      unfold ringImageBody
      rw [show -ringRadius w l t = -ringRadius w l t/2 + -ringRadius w l t/2 by ring,Real.exp_add]
      ring
    _ ≤ _ := by
      have hc := mul_le_mul htwo hone (by positivity : 0 ≤ ringRadius w l t*Real.exp (-ringRadius w l t/2))
        (by positivity : 0 ≤ 4/L)
      calc
        _ ≤ ((4/L)*2)*(ringHeatEnvelope P t*windingEnvelope P L w) :=
          mul_le_mul hc (ringHalfBody_bound P w L l t ht hL hl) (by positivity) (by positivity)
        _ = _ := by ring

theorem ringImageBody_measurable (P : PositiveRingHeat) (w : ℤ) (l : ℝ) :
    Measurable (ringImageBody P w l) := by
  have h := P.measurable
  unfold ringImageBody ringRadius
  fun_prop

theorem ringImageRate_measurable (P : PositiveRingHeat) (w : ℤ) (l : ℝ) :
    Measurable (ringImageRate P w l) := by
  have h := ringImageBody_measurable P w l
  unfold ringImageRate ringRadius
  fun_prop

theorem ringImageBody_integrable (P : PositiveRingHeat) (w : ℤ) (l : ℝ) (hl : 0 < l) :
    Integrable (ringImageBody P w l) ringTime := by
  refine ((ringHeatEnvelope_int P).mul_const (windingEnvelope P l w)).mono'
    (ringImageBody_measurable P w l).aestronglyMeasurable ?_
  filter_upwards [ringTime_ae] with t ht
  exact ringImageBody_bound P w l l t ht hl (by linarith)

theorem ringImageRate_integrable (P : PositiveRingHeat) (w : ℤ) (l : ℝ) (hl : 0 < l) :
    Integrable (ringImageRate P w l) ringTime := by
  refine (((ringHeatEnvelope_int P).mul_const (windingEnvelope P l w)).const_mul (8/l)).mono'
    (ringImageRate_measurable P w l).aestronglyMeasurable ?_
  filter_upwards [ringTime_ae] with t ht
  exact ringImageRate_bound P w l l t ht hl (by linarith)

theorem ringImage_hasDeriv (P : PositiveRingHeat) (w : ℤ) (L : ℝ) (hL : 0 < L) :
    HasDerivAt (ringImage P w) (ringRate P w L) L := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=ringTime) (F:=ringImageBody P w) (F':=ringImageRate P w) (s:=Ioi (L/2))
    (bound:=fun t => (8/L)*(ringHeatEnvelope P t*windingEnvelope P L w))
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall (fun l => (ringImageBody_measurable P w l).aestronglyMeasurable))
    (ringImageBody_integrable P w L hL) (ringImageRate_measurable P w L).aestronglyMeasurable
    ?_ (((ringHeatEnvelope_int P).mul_const (windingEnvelope P L w)).const_mul (8/L)) ?_).2
  · filter_upwards [ringTime_ae] with t ht
    exact fun l hl => ringImageRate_bound P w L l t ht hL hl
  · filter_upwards [ringTime_ae] with t ht
    intro l hl
    have hl' : 0 < l := by linarith [show L/2 < l from hl]
    have hr : HasDerivAt (fun l => ringRadius w l t) (2*ringRadius w l t/l) l := by
      unfold ringRadius
      convert ((((hasDerivAt_id l).const_mul (w:ℝ)).pow 2).div_const (4*t)) using 1
      · funext u
        simp only [Pi.pow_apply,id_eq]
      · simp only [id_eq]
        field_simp
        ring
    have H := hr.neg.exp.const_mul (P.H t)
    have he : (fun u => ringImageBody P w u t) =
      (fun u => P.H t*Real.exp (-ringRadius w u t)) := rfl
    rw [he]
    convert H using 1
    unfold ringImageRate ringImageBody
    simp only [Pi.neg_apply]
    ring

private theorem winding_norm_int_bound (P : PositiveRingHeat) (w : ℤ) (L B : ℝ)
    {f : ℝ → ℝ} (hi : Integrable f ringTime)
    (hb : ∀ᵐ t ∂ringTime, ‖f t‖ ≤ B*(ringHeatEnvelope P t*windingEnvelope P L w)) :
    (∫ t, ‖f t‖ ∂ringTime) ≤ B*((2*P.amplitude/P.gap)*windingEnvelope P L w) := by
  calc
    _ ≤ ∫ t, B*(ringHeatEnvelope P t*windingEnvelope P L w) ∂ringTime :=
      integral_mono_ae hi.norm (((ringHeatEnvelope_int P).mul_const _).const_mul _) hb
    _ = _ := by rw [integral_const_mul,integral_mul_const,ringHeatEnvelope_integral]

theorem ringImage_norm_le (P : PositiveRingHeat) (w : ℤ) (L l : ℝ)
    (hL : 0 < L) (hl : L/2 < l) :
    ‖ringImage P w l‖ ≤ (2*P.amplitude/P.gap)*windingEnvelope P L w := by
  have hl' : 0 < l := by linarith
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [one_mul] using winding_norm_int_bound P w L 1
    (ringImageBody_integrable P w l hl') (by
      filter_upwards [ringTime_ae] with t ht
      simpa only [one_mul] using ringImageBody_bound P w L l t ht hL hl)

theorem ringRate_norm_le (P : PositiveRingHeat) (w : ℤ) (L l : ℝ)
    (hL : 0 < L) (hl : L/2 < l) :
    ‖ringRate P w l‖ ≤ ((8/L)*(2*P.amplitude/P.gap))*windingEnvelope P L w := by
  have hl' : 0 < l := by linarith
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [mul_assoc] using winding_norm_int_bound P w L (8/L)
    (ringImageRate_integrable P w l hl') (by
      filter_upwards [ringTime_ae] with t ht
      exact ringImageRate_bound P w L l t ht hL hl)

theorem ringPressureImage_eq_rate (P : PositiveRingHeat) (w : ℤ) (l : ℝ) (hl : 0 < l) :
    ringPressureImage P w l = -l*ringRate P w l := by
  unfold ringPressureImage ringRate
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by unfold ringImageRate; field_simp)

def ringImageEnergy (P : PositiveRingHeat) (θ l : ℝ) : ℝ :=
  (8*Real.pi)⁻¹ * ∑' w : ℤ, Real.cos ((w:ℝ)*θ)*ringImage P w l

def ringAxialTension (P : PositiveRingHeat) (θ l : ℝ) : ℝ :=
  deriv (fun l => l*ringImageEnergy P θ l) l

def ringAxialNullStress (P : PositiveRingHeat) (θ l : ℝ) : ℝ :=
  ringImageEnergy P θ l-ringAxialTension P θ l

theorem windingEnergy_summable (P : PositiveRingHeat) (θ l : ℝ) (hl : 0 < l) :
    Summable (fun w : ℤ => Real.cos ((w:ℝ)*θ)*ringImage P w l) := by
  refine ((windingEnvelope_summable P l hl).mul_left (2*P.amplitude/P.gap)).of_norm_bounded ?_
  intro w
  rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
    (ringImage_norm_le P w l l hl (by linarith))

theorem windingRate_summable (P : PositiveRingHeat) (θ l : ℝ) (hl : 0 < l) :
    Summable (fun w : ℤ => Real.cos ((w:ℝ)*θ)*ringRate P w l) := by
  refine ((windingEnvelope_summable P l hl).mul_left ((8/l)*(2*P.amplitude/P.gap))).of_norm_bounded ?_
  intro w
  rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
    (ringRate_norm_le P w l l hl (by linarith))

theorem ringImageEnergy_hasDeriv (P : PositiveRingHeat) (θ L : ℝ) (hL : 0 < L) :
    HasDerivAt (ringImageEnergy P θ)
      ((8*Real.pi)⁻¹ * ∑' w : ℤ, Real.cos ((w:ℝ)*θ)*ringRate P w L) L := by
  have hs := ((windingEnvelope_summable P L hL).mul_left ((8/L)*(2*P.amplitude/P.gap)))
  have H := hasDerivAt_tsum_of_isPreconnected
    (g:=fun (w : ℤ) l => Real.cos ((w:ℝ)*θ)*ringImage P w l)
    (g':=fun (w : ℤ) l => Real.cos ((w:ℝ)*θ)*ringRate P w l)
    (t:=Ioi (L/2)) hs isOpen_Ioi isPreconnected_Ioi
    (fun w l hl => (ringImage_hasDeriv P w l (by linarith [show L/2 < l from hl])).const_mul _)
    (fun w l hl => by
       rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
       exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
         (ringRate_norm_le P w L l hL hl))
    (by show L/2 < L; linarith) (windingEnergy_summable P θ L hL)
    (by show L/2 < L; linarith)
  exact H.const_mul _

/-- Regulator-independent HasSum of all winding pressure terms. -/
theorem windingPressure_summable (P : PositiveRingHeat) (θ l : ℝ) (hl : 0 < l) :
    Summable (fun w : ℤ => Real.cos ((w:ℝ)*θ)*ringPressureImage P w l) := by
  have he (w : ℤ) : Real.cos ((w:ℝ)*θ)*ringPressureImage P w l =
    -l*(Real.cos ((w:ℝ)*θ)*ringRate P w l) := by
    rw [ringPressureImage_eq_rate P w l hl]
    ring
  simp_rw [he]
  exact (windingRate_summable P θ l hl).mul_left _

/-- Differentiate the proper-length rest energy at fixed loads and
twist. The image pressure is the actual axial null contraction, not
an identification with the uniform-turn reading. -/
theorem ringAxialNullStress_image_sum (P : PositiveRingHeat) (θ l : ℝ) (hl : 0 < l) :
    ringAxialNullStress P θ l = (8*Real.pi)⁻¹ * ∑' w : ℤ,
      Real.cos ((w:ℝ)*θ)*ringPressureImage P w l := by
  have H := ((hasDerivAt_id l).mul (ringImageEnergy_hasDeriv P θ l hl)).deriv
  unfold ringAxialNullStress ringAxialTension
  change ringImageEnergy P θ l - deriv (id * ringImageEnergy P θ) l = _
  rw [H]
  have he (w : ℤ) : Real.cos ((w:ℝ)*θ)*ringPressureImage P w l =
    -l*(Real.cos ((w:ℝ)*θ)*ringRate P w l) := by
    rw [ringPressureImage_eq_rate P w l hl]
    ring
  simp_rw [he]
  rw [tsum_mul_left]
  simp only [id_eq,one_mul]
  ring

/-- In the exact manuscript form, absolutely integrable sum and integral
may be exchanged in the null stress. -/
theorem ringAxialNullStress_image_integral (P : PositiveRingHeat) (θ l : ℝ) (hl : 0 < l) :
    ringAxialNullStress P θ l = (8*Real.pi)⁻¹ *
      ∫ t, P.H t * (∑' w : ℤ, 2*ringRadius w l t*Real.cos ((w:ℝ)*θ) *
        Real.exp (-ringRadius w l t)) ∂ringTime := by
  let f := fun (w : ℤ) t => Real.cos ((w:ℝ)*θ) *
    (2*ringRadius w l t*ringImageBody P w l t)
  have he (w : ℤ) (t : ℝ) : f w t = (-l*Real.cos ((w:ℝ)*θ))*ringImageRate P w l t := by
    unfold f ringImageRate
    field_simp <;> ring
  have hI (w : ℤ) : Integrable (f w) ringTime := by
    rw [show f w = (fun t => (-l*Real.cos ((w:ℝ)*θ))*ringImageRate P w l t) from funext (he w)]
    exact (ringImageRate_integrable P w l hl).const_mul _
  have hS : Summable (fun w : ℤ => ∫ t, ‖f w t‖ ∂ringTime) := by
    refine ((windingEnvelope_summable P l hl).mul_left (l*((8/l)*(2*P.amplitude/P.gap)))).of_norm_bounded ?_
    intro w
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have hb := winding_norm_int_bound P w l (l*(8/l)) (hI w) (by
      filter_upwards [ringTime_ae] with t ht
      rw [he,norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg hl.le,
        Real.norm_eq_abs (Real.cos _),mul_assoc,mul_assoc]
      calc
        _ ≤ l*‖ringImageRate P w l t‖ := mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)) hl.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (ringImageRate_bound P w l l t ht hl (by linarith)) hl.le)
    simpa only [mul_assoc] using hb
  have hi := integral_tsum_of_summable_integral_norm hI hS
  rw [ringAxialNullStress_image_sum P θ l hl]
  congr 1
  have hf (w : ℤ) : Real.cos ((w:ℝ)*θ)*ringPressureImage P w l = ∫ t, f w t ∂ringTime := by
    unfold f ringPressureImage
    rw [integral_const_mul]
  simp_rw [hf]
  rw [hi]
  apply integral_congr_ae
  filter_upwards with t
  unfold f ringImageBody
  rw [← tsum_mul_left]
  exact tsum_congr (fun _ => by ring)

theorem ringPressureImage_pos (P : PositiveRingHeat) (w : ℤ) (hw : w ≠ 0)
    (l : ℝ) (hl : 0 < l) : 0 < ringPressureImage P w l := by
  let f := fun t => 2*ringRadius w l t*ringImageBody P w l t
  have hI : Integrable f ringTime := by
    have he (t : ℝ) : f t = -l*ringImageRate P w l t := by
      unfold f ringImageRate
      field_simp
    rw [show f = (fun t => -l*ringImageRate P w l t) from funext he]
    exact (ringImageRate_integrable P w l hl).const_mul _
  have hp : ∀ᵐ t ∂ringTime, 0 < f t := by
    filter_upwards [ringTime_ae] with t ht
    have hw' : (w:ℝ) ≠ 0 := by exact_mod_cast hw
    have hR : 0 < ringRadius w l t := by
      unfold ringRadius
      exact div_pos (sq_pos_of_ne_zero (mul_ne_zero hw' hl.ne')) (by positivity)
    unfold f ringImageBody
    exact mul_pos (by positivity) (mul_pos (P.bounds t ht).1 (Real.exp_pos _))
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h => h.le)) hI).2
  have hs : Function.support f =ᵐ[ringTime] univ := by
    filter_upwards [hp] with t ht
    simp [Function.mem_support,ht.ne']
  rw [measure_congr hs]
  unfold ringTime
  rw [Measure.restrict_apply_univ,Real.volume_Ioi]
  simp

theorem ringPressureImage_nonneg (P : PositiveRingHeat) (w : ℤ) (l : ℝ) (hl : 0 < l) :
    0 ≤ ringPressureImage P w l := by
  by_cases hw : w=0
  · subst w
    simp [ringPressureImage,ringRadius]
  · exact (ringPressureImage_pos P w hw l hl).le

/-- A periodic occupied population has strictly positive axial stress,
even though the uniform inertia is measured by the static lever. -/
theorem ring_periodic_nullStress_positive (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) :
    0 < ringAxialNullStress P 0 l := by
  rw [ringAxialNullStress_image_sum P 0 l hl]
  simp only [mul_zero,Real.cos_zero,one_mul]
  apply mul_pos (by positivity)
  have hs : Summable (fun w : ℤ => ringPressureImage P w l) := by
    simpa only [mul_zero,Real.cos_zero,one_mul] using windingPressure_summable P 0 l hl
  have hm := hs.sum_le_tsum {1} (fun w _ => ringPressureImage_nonneg P w l hl)
  exact (ringPressureImage_pos P 1 one_ne_zero l hl).trans_le (by simpa using hm)

/-- Instantiate all image bounds on the actual reciprocal loaded-mass
probability kernel and the two positive exposure widths. -/
def loadedAxialHeat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SAQG.Quantum.SpectralPort ι) (x a b δ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    PositiveRingHeat where
  H := axialHeat S x a b
  measurable := axialHeat_measurable S x a b
  amplitude := a*b
  gap := δ
  amplitude_pos := mul_pos ha hb
  gap_pos := hd
  bounds := fun t ht => axialHeat_bounds S x a b δ t ha hb ht.le hg

theorem loaded_periodic_nullStress_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SAQG.Quantum.SpectralPort ι) (x a b δ l : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hl : 0 < l) :
    0 < ringAxialNullStress (loadedAxialHeat S x a b δ ha hb hd hg) 0 l :=
  ring_periodic_nullStress_positive _ _ hl

#print axioms ringAxialNullStress_image_integral
#print axioms loaded_periodic_nullStress_positive
end SAQG.Full.Dynamics
