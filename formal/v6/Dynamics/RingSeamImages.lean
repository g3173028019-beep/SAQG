import Dynamics.RingDirectAnti

/-! Flat one-periodic/three-antiperiodic discrete seam (len:seam).
The long-side witness uses a scaled proper-time bound on the actual
positive loaded gap measure; no single-lowest-level asymptotic or
K₁ expansion is needed for the existence of a minimum. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics

def seamMeanDensity (P : PositiveRingHeat) (l : ℝ) : ℝ :=
  (ringImageEnergy P 0 l+3*ringImageEnergy P Real.pi l)/4

def seamWindingWeight (w : ℤ) : ℝ := (1+3*Real.cos ((w:ℝ)*Real.pi))/4

def infiniteRingDensity (P : PositiveRingHeat) : ℝ :=
  (8*Real.pi)⁻¹*(∫ t, P.H t ∂ringTime)

def nonzeroRingImage (P : PositiveRingHeat) (l : ℝ) (w : ℤ) : ℝ :=
  if w=0 then 0 else ringImage P w l

def periodicImageExcess (P : PositiveRingHeat) (l : ℝ) : ℝ :=
  (8*Real.pi)⁻¹*(∑' w, nonzeroRingImage P l w)

theorem seamWindingWeight_parity (w : ℤ) :
    seamWindingWeight w = (1+3*((-1:ℝ)^w))/4 := by
  rw [seamWindingWeight,Real.cos_int_mul_pi]

theorem seamMeanDensity_images (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) :
    seamMeanDensity P l = (8*Real.pi)⁻¹ *
      ∑' w : ℤ, seamWindingWeight w * ringImage P w l := by
  have hs : Summable (fun w : ℤ => ringImage P w l) :=
    by simpa only [mul_zero, Real.cos_zero,one_mul] using windingEnergy_summable P 0 l hl
  have hπ := windingEnergy_summable P Real.pi l hl
  have h (w : ℤ) : seamWindingWeight w * ringImage P w l =
    (1/4:ℝ)*(ringImage P w l+3*(Real.cos ((w:ℝ)*Real.pi)*ringImage P w l)) := by
    unfold seamWindingWeight
    ring
  unfold seamMeanDensity ringImageEnergy
  simp only [mul_zero,Real.cos_zero,one_mul]
  simp_rw [h,tsum_mul_left,hs.tsum_add (hπ.mul_left 3),tsum_mul_left]
  ring

theorem ringImage_pos (P : PositiveRingHeat) (w : ℤ) (l : ℝ) (hl : 0 < l) :
    0 < ringImage P w l := by
  have H : ∀ᵐ t ∂ringTime, 0 < ringImageBody P w l t := by
    filter_upwards [ringTime_ae] with t ht
    exact mul_pos (P.bounds t ht).1 (Real.exp_pos _)
  have hS : Function.support (ringImageBody P w l) =ᵐ[ringTime] univ := by
    filter_upwards [H] with t ht
    simp [Function.mem_support,ht.ne']
  unfold ringImage
  apply (integral_pos_iff_support_of_nonneg_ae (H.mono fun _ ht => ht.le)
    (ringImageBody_integrable P w l hl)).2
  rw [measure_congr hS,ringTime,Measure.restrict_apply_univ,Real.volume_Ioi]
  simp

theorem nonzeroRingImage_nonneg (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) (w : ℤ) :
    0 ≤ nonzeroRingImage P l w := by
  unfold nonzeroRingImage
  split_ifs
  · rfl
  · exact (ringImage_pos P w l hl).le

theorem nonzeroRingImage_summable (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) :
    Summable (nonzeroRingImage P l) := by
  have hs : Summable (fun w : ℤ => ringImage P w l) :=
    by simpa only [mul_zero,Real.cos_zero,one_mul] using windingEnergy_summable P 0 l hl
  refine hs.of_nonneg_of_le (nonzeroRingImage_nonneg P l hl) ?_
  intro w
  unfold nonzeroRingImage
  split_ifs
  · exact (ringImage_pos P w l hl).le
  · rfl

theorem periodicImageExcess_pos (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) :
    0 < periodicImageExcess P l := by
  unfold periodicImageExcess
  apply mul_pos (by positivity)
  have h := (nonzeroRingImage_summable P l hl).le_tsum (1:ℤ)
    (fun w _ => nonzeroRingImage_nonneg P l hl w)
  unfold nonzeroRingImage at h
  rw [ite_eq_right one_ne_zero] at h
  exact (ringImage_pos P 1 l hl).trans_le h

theorem periodicEnergy_split (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) :
    ringImageEnergy P 0 l = infiniteRingDensity P+periodicImageExcess P l := by
  have hs : Summable (fun w : ℤ => ringImage P w l) :=
    by simpa only [mul_zero,Real.cos_zero,one_mul] using windingEnergy_summable P 0 l hl
  unfold ringImageEnergy infiniteRingDensity periodicImageExcess
  simp only [mul_zero,Real.cos_zero,one_mul]
  rw [hs.tsum_eq_add_tsum_ite (0:ℤ)]
  have h : ringImage P 0 l = ∫ t, P.H t ∂ringTime := by
    simp [ringImage,ringImageBody,ringRadius]
  rw [h,← mul_add]
  rfl

theorem seamMeanDensity_doubled_excess (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) :
    seamMeanDensity P l =
      infiniteRingDensity P+(3*periodicImageExcess P (2*l)-periodicImageExcess P l)/2 := by
  unfold seamMeanDensity
  rw [ring_antiperiodic_image_doubling P l hl,periodicEnergy_split P l hl,
    periodicEnergy_split P (2*l) (by positivity)]
  ring

private theorem loadedAxialHeat_time_double_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (x a b δ t : ℝ) (ht : 0 ≤ t) (hg : ∀ i, δ ≤ S.mass i^2) :
    axialHeat S x a b (2*t) ≤ Real.exp (-(δ*t))*axialHeat S x a b t := by
  unfold axialHeat
  rw [← integral_const_mul]
  refine integral_mono_ae (axialHeat_integrable_atom S x a b δ (2*t) (by positivity) hg)
    ((axialHeat_integrable_atom S x a b δ t ht hg).const_mul _) ?_
  filter_upwards [axialGapMeasure_gap S x a b δ hg] with y hy
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg ht (sub_nonneg.2 hy)])

private theorem image_radius_double (w : ℤ) (l t : ℝ) :
    ringRadius w (2*l) (2*t) = 2*ringRadius w l t := by
  unfold ringRadius
  ring

private theorem radius_mass_bound (w : ℤ) (l t δ : ℝ) (_hl : 0 < l)
    (ht : 0 < t) (hd : 0 < δ) :
    |(w:ℝ)| *l*Real.sqrt δ ≤ δ*t+ringRadius w l t := by
  have H : δ*t+ringRadius w l t-|(w:ℝ)| *l*Real.sqrt δ =
      (Real.sqrt δ*t-|(w:ℝ)| *(l/2))^2/t := by
    have hw : |(w:ℝ)|^2 = (w:ℝ)^2 := sq_abs _
    have H2 : (Real.sqrt δ*t-|(w:ℝ)| *(l/2))^2 =
      δ*t^2-|(w:ℝ)| *l*Real.sqrt δ*t+(w:ℝ)^2*l^2/4 := by
      calc
        _ = (Real.sqrt δ)^2*t^2-|(w:ℝ)| *l*Real.sqrt δ*t+|(w:ℝ)|^2*l^2/4 := by ring
        _ = _ := by rw [hw,Real.sq_sqrt hd.le]
    rw [H2]
    unfold ringRadius
    field_simp
    ring
  have hq : 0 ≤ (Real.sqrt δ*t-|(w:ℝ)| *(l/2))^2/t := by positivity
  linarith

/-- Uniform doubling decay on the actual finite mixed gap measure. -/
theorem loaded_image_double_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (x a b δ l : ℝ) (w : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hl : 0 < l) :
    let P := loadedAxialHeat S x a b δ ha hb hd hg
    ringImage P w (2*l) ≤ (2*Real.exp (-|(w:ℝ)| *l*Real.sqrt δ))*ringImage P w l := by
  intro P
  have hscale : ringImage P w (2*l) = 2*∫ t, ringImageBody P w (2*l) (2*t) ∂ringTime := by
    unfold ringImage ringTime
    simpa only [smul_eq_mul,mul_zero] using
      (integral_comp_mul_left_Ioi' (ringImageBody P w (2*l)) 0 (by norm_num : (0:ℝ) < 2)).symm
  rw [hscale]
  unfold ringImage
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← integral_const_mul]
  have hi : Integrable (fun t => ringImageBody P w (2*l) (2*t)) ringTime := by
    have H := (integrableOn_Ioi_comp_mul_left_iff (ringImageBody P w (2*l)) 0
      (by norm_num : (0:ℝ) < 2)).2
    exact H (by simpa only [mul_zero,ringTime,IntegrableOn] using ringImageBody_integrable P w (2*l) (by positivity))
  apply integral_mono_ae hi ((ringImageBody_integrable P w l hl).const_mul _)
  filter_upwards [ringTime_ae] with t ht
  have hH := loadedAxialHeat_time_double_le S x a b δ t ht.le hg
  have hC := radius_mass_bound w l t δ hl ht hd
  unfold ringImageBody
  change _ ≤ Real.exp (-|(w:ℝ)| *l*Real.sqrt δ)*(axialHeat S x a b t*Real.exp (-ringRadius w l t))
  rw [image_radius_double]
  calc
    _ ≤ (Real.exp (-(δ*t))*axialHeat S x a b t)*Real.exp (-(2*ringRadius w l t)) :=
      mul_le_mul_of_nonneg_right hH (Real.exp_pos _).le
    _ = (axialHeat S x a b t*Real.exp (-ringRadius w l t)) *
          Real.exp (-(δ*t+ringRadius w l t)) := by
      rw [show -(δ*t+ringRadius w l t) = -(δ*t)+-ringRadius w l t by ring,Real.exp_add]
      rw [show -(2*ringRadius w l t) = -ringRadius w l t+-ringRadius w l t by ring,Real.exp_add]
      ring
    _ ≤ _ := by
      rw [mul_comm (Real.exp _) (axialHeat S x a b t*Real.exp (-ringRadius w l t))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
        (mul_nonneg (axialHeat_bounds S x a b δ t ha hb ht.le hg).1.le (Real.exp_pos _).le)

private theorem int_abs_floor (w : ℤ) (hw : w ≠ 0) : 1 ≤ |(w:ℝ)| := by
  have h : (1:ℤ) ≤ |w| := by
    rcases lt_or_gt_of_ne hw with hw' | hw'
    · rw [abs_of_neg hw']
      omega
    · rw [abs_of_pos hw']
      omega
  exact_mod_cast h

theorem loaded_periodicExcess_double_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (x a b δ l : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hl : 0 < l) :
    let P := loadedAxialHeat S x a b δ ha hb hd hg
    periodicImageExcess P (2*l) ≤ (2*Real.exp (-l*Real.sqrt δ))*periodicImageExcess P l := by
  intro P
  let C := 2*Real.exp (-l*Real.sqrt δ)
  have hs := nonzeroRingImage_summable P (2*l) (by positivity)
  have hs' := (nonzeroRingImage_summable P l hl).mul_left C
  have H (w : ℤ) : nonzeroRingImage P (2*l) w ≤ C*nonzeroRingImage P l w := by
    by_cases hw : w=0
    · simp [nonzeroRingImage,hw]
    simp only [nonzeroRingImage,ite_eq_right hw,C]
    refine (loaded_image_double_le S x a b δ l w ha hb hd hg hl).trans ?_
    have h := mul_le_mul_of_nonneg_right (int_abs_floor w hw)
      (show 0 ≤ l*Real.sqrt δ by positivity)
    have hE : Real.exp (-|(w:ℝ)| *l*Real.sqrt δ) ≤ Real.exp (-l*Real.sqrt δ) :=
      Real.exp_le_exp.2 (by nlinarith)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 2))
      (ringImage_pos P w l hl).le
  have h := hs.tsum_le_tsum H hs'
  rw [tsum_mul_left] at h
  unfold periodicImageExcess
  change _ ≤ C*((8*Real.pi)⁻¹ * ∑' w, nonzeroRingImage P l w)
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Strict sufficient long-side threshold, uniform for any positive
gap of the actual mixed support. Not the location or uniqueness
of the minimum, and does not use the single-eigenvalue asymptotic. -/
theorem loaded_seam_below_infinite
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (x a b δ l : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hl : 0 < l) (hL : Real.log 6 / Real.sqrt δ < l) :
    let P := loadedAxialHeat S x a b δ ha hb hd hg
    seamMeanDensity P l < infiniteRingDensity P := by
  intro P
  have hA := loaded_periodicExcess_double_le S x a b δ l ha hb hd hg hl
  change periodicImageExcess P (2*l) ≤ (2*Real.exp (-l*Real.sqrt δ))*periodicImageExcess P l at hA
  have hlog := (div_lt_iff₀ (Real.sqrt_pos.2 hd)).1 hL
  have hE : Real.exp (-l*Real.sqrt δ) < 1/6 := by
    have h := Real.exp_lt_exp.2
      (show -l*Real.sqrt δ < -Real.log 6 by linarith)
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<6)] at h
    simpa only [one_div] using h
  have hI := periodicImageExcess_pos P l hl
  have hB := mul_lt_mul_of_pos_right hE hI
  rw [seamMeanDensity_doubled_excess P l hl]
  linarith

private theorem periodicImageExcess_bound_atTop (P : PositiveRingHeat) (l : ℝ) (hl : 1 ≤ l) :
    periodicImageExcess P l ≤ ((8*Real.pi)⁻¹*(2*P.amplitude/P.gap)*
      (∑' w : ℤ, windingEnvelope P 1 w))*Real.exp (-(l-1)*(Real.sqrt P.gap/4)) := by
  have hl' : 0 < l := lt_of_lt_of_le zero_lt_one hl
  let C := (2*P.amplitude/P.gap)*Real.exp (-(l-1)*(Real.sqrt P.gap/4))
  have hB : 0 ≤ 2*P.amplitude/P.gap :=
    div_nonneg (mul_nonneg (by norm_num) P.amplitude_pos.le) P.gap_pos.le
  have hg (w : ℤ) : nonzeroRingImage P l w ≤ C*windingEnvelope P 1 w := by
    by_cases hw : w=0
    · simp only [nonzeroRingImage,ite_eq_left hw]
      unfold C windingEnvelope
      exact mul_nonneg (mul_nonneg hB (Real.exp_pos _).le) (Real.exp_pos _).le
    rw [nonzeroRingImage,ite_eq_right hw,← Real.norm_of_nonneg (ringImage_pos P w l hl').le]
    refine (ringImage_norm_le P w l l hl' (half_lt_self hl')).trans ?_
    unfold C windingEnvelope
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
    have h := mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 (int_abs_floor w hw))
    have H := mul_nonneg h (Real.sqrt_nonneg P.gap)
    nlinarith
  have hs := nonzeroRingImage_summable P l hl'
  have hs' := (windingEnvelope_summable P 1 one_pos).mul_left C
  have H := hs.tsum_le_tsum hg hs'
  rw [tsum_mul_left] at H
  unfold periodicImageExcess
  calc
    _ ≤ (8*Real.pi)⁻¹*(C*∑' w, windingEnvelope P 1 w) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by unfold C; ring

theorem periodicImageExcess_atTop (P : PositiveRingHeat) :
    Tendsto (periodicImageExcess P) atTop (𝓝 0) := by
  let a := Real.sqrt P.gap/4
  let C := (8*Real.pi)⁻¹*(2*P.amplitude/P.gap)*(∑' w : ℤ, windingEnvelope P 1 w)
  have ha : 0 < a := div_pos (Real.sqrt_pos.2 P.gap_pos) (by norm_num)
  have ha' : -a < 0 := neg_neg_of_pos ha
  have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha')
  have h' : Tendsto (fun l : ℝ => C*Real.exp (-(l-1)*a)) atTop (𝓝 0) := by
    have hC : Tendsto (fun l : ℝ => (C*Real.exp a)*Real.exp (-a*l)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,id_eq,mul_zero] using h.const_mul (C*Real.exp a)
    convert hC using 1
    funext l
    rw [show -(l-1)*a = a+-a*l by ring,Real.exp_add]
    unfold C
    ring
  refine squeeze_zero' ?_ ?_ h'
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with l hl
    unfold periodicImageExcess
    exact mul_nonneg (by positivity) (tsum_nonneg (nonzeroRingImage_nonneg P l (by linarith)))
  · exact (eventually_ge_atTop (1:ℝ)).mono (fun l hl => periodicImageExcess_bound_atTop P l hl)

theorem seamMeanDensity_atTop (P : PositiveRingHeat) :
    Tendsto (seamMeanDensity P) atTop (𝓝 (infiniteRingDensity P)) := by
  have h2 := (periodicImageExcess_atTop P).comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have h0 : Tendsto (fun _ : ℝ => infiniteRingDensity P) atTop (𝓝 (infiniteRingDensity P)) :=
    tendsto_const_nhds
  have h := h0.add (((h2.const_mul 3).sub (periodicImageExcess_atTop P)).div_const 2)
  simp only [Function.comp_def,id_eq,mul_zero,sub_zero,zero_div,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  exact (seamMeanDensity_doubled_excess P l hl).symm

#print axioms loaded_seam_below_infinite
#print axioms seamMeanDensity_atTop
end SAQG.Full.Dynamics
