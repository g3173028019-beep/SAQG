import Dynamics.PressurePhaseMeasured
import Dynamics.PressureRatioIdentity

/-! Explicit cubic error for the unfitted pressure contrast, on a joint
weak-loading interval. Prove in squared-gap units first; dimensional
rescaling is derived for the measured integrals, rather than assumed. -/
noncomputable section
open MeasureTheory
open SAQG.Full.Dynamics.PressureGapExpansion
namespace SAQG.Full.Dynamics.PressureLineMoments

theorem phaseOne_scale_actual (y a b : ℝ) (hy : 0<y) :
    actualPhaseOne y a b 1 = y⁻¹ * actualPhaseOne 1 (a/y) (b/y) 1 := by
  unfold actualPhaseOne
  rw [← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro w
  have h : y+1*shiftReadout a b w = y*(1+1*shiftReadout (a/y) (b/y) w) := by
    unfold shiftReadout
    field_simp [hy.ne']
  rw [h,mul_inv]

theorem phaseTwo_scale_actual (y a b : ℝ) (hy : 0<y) :
    actualPhaseTwo y a b 1 = y⁻¹^2 * actualPhaseTwo 1 (a/y) (b/y) 1 := by
  unfold actualPhaseTwo
  rw [← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro w
  have h : y+1*shiftReadout a b w = y*(1+1*shiftReadout (a/y) (b/y) w) := by
    unfold shiftReadout
    field_simp [hy.ne']
  rw [h,mul_inv,mul_pow]

theorem lineRatio_scale_actual (y a b : ℝ) (hy : 0<y) :
    shiftedLineMomentRatio y a b 1 =
      y⁻¹*shiftedLineMomentRatio 1 (a/y) (b/y) 1 := by
  unfold shiftedLineMomentRatio
  simp only [one_mul]
  have hA : y+a = y*(1+a/y) := by field_simp [hy.ne']
  have hB : y+b = y*(1+b/y) := by field_simp [hy.ne']
  have hC : y+(a+b) = y*(1+(a/y+b/y)) := by field_simp [hy.ne']
  rw [hC,hA,hB,mul_inv,mul_inv,mul_inv]
  ring

private theorem real_one_phase_bound (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hsmall : a+b≤1/4) :
    |actualPhaseTwo 1 a b 1/(6*actualPhaseOne 1 a b 1) -
      phaseSeries 1 ((a+b)/2) ((a^2+b^2)/3+a*b/2) 1| ≤ 8*(a+b)^3 := by
  let r := a+b
  let p := (a+b)/2
  let q := (a^2+b^2)/3+a*b/2
  let F := actualPhaseOne 1 a b 1
  let G := actualPhaseTwo 1 a b 1
  let P := phaseSeries 1 p q 1
  have hr : 0≤r := add_nonneg ha hb
  have hr₁ : r≤1 := by dsimp [r]; linarith
  have hp : 0≤p := by unfold p; positivity
  have hp' : p≤r := by unfold p r; linarith
  have hq : 0≤q := by unfold q; positivity
  have hq' : q≤r^2 := by unfold q r; nlinarith [mul_nonneg ha hb,sq_nonneg a,sq_nonneg b]
  have hr₂ : r^2≤1 := by nlinarith [mul_nonneg hr (sub_nonneg.2 hr₁)]
  have hr₃ : r^3≤r := by nlinarith [mul_nonneg hr (sub_nonneg.2 hr₂)]
  have hr₄ : r^4≤r^3 := by nlinarith [mul_nonneg (pow_nonneg hr 3) (sub_nonneg.2 hr₁)]
  have hp₂ : p^2≤r^2 := pow_le_pow_left₀ hp hp' _
  have h₁ : |F-(1-p+q)|≤r^3 := by
    simpa [F,p,q,r,scalarSeriesOne] using
      (actual_phase_one_remainder 1 a b 1 (by norm_num) ha hb (by norm_num))
  have h₂ : |G-(1-2*p+3*q)|≤4*r^3 := by
    simpa [G,p,q,r,scalarSeriesTwo] using
      (actual_phase_two_remainder 1 a b 1 (by norm_num) ha hb (by norm_num))
  have HF : (1/2:ℝ)≤F := by
    have hlo := (abs_le.mp h₁).1
    have hsmall' : r≤1/4 := hsmall
    linarith
  have hP : |P|≤1 := by
    have e : P=(1-p+2*q-p^2)/6 := by unfold P phaseSeries; norm_num; ring
    rw [e,abs_le]
    constructor <;> linarith [sq_nonneg p]
  have hpoly : |3*p*q-p^3-(2*q^2-p^2*q)|≤7*r^3 := by
    have h₃ : p*q≤r^3 := (mul_le_mul hp' hq' hq hr).trans_eq (by ring)
    have h₄ : p^3≤r^3 := pow_le_pow_left₀ hp hp' _
    have h₅ : q^2≤r^4 := (pow_le_pow_left₀ hq hq' 2).trans_eq (by ring)
    have h₆ : p^2*q≤r^4 := (mul_le_mul hp₂ hq' hq (sq_nonneg _)).trans_eq (by ring)
    rw [abs_le]
    constructor <;> linarith [mul_nonneg hp hq,pow_nonneg hp 3,sq_nonneg q,mul_nonneg (sq_nonneg p) hq]
  have hc := phase_ratio_remainder_polynomial 1 p q 1 (by norm_num)
  simp only [scalarSeriesOne,scalarSeriesTwo,one_pow,one_mul,mul_one,div_one] at hc
  have Hrewrite : G-6*P*F =
      (G-(1-2*p+3*q)) - 6*P*(F-(1-p+q)) + (3*p*q-p^3-(2*q^2-p^2*q)) := by
    change 1-2*p+3*q-6*P*(1-p+q)=_ at hc
    linear_combination hc
  have hmul : |6*P*(F-(1-p+q))|≤6*r^3 := by
    rw [abs_mul,abs_mul,show |(6:ℝ)|=6 by norm_num]
    exact mul_le_mul (by linarith [hP]) h₁ (abs_nonneg _) (by norm_num)
  have hN : |G-6*P*F|≤17*r^3 := by
    rw [Hrewrite]
    have e := (abs_add_le ((G-(1-2*p+3*q))-6*P*(F-(1-p+q))) _).trans
      (add_le_add (abs_sub _ _) hpoly)
    linarith
  change |G/(6*F)-P|≤8*r^3
  have hFpos : 0<6*F := by linarith
  have he : G/(6*F)-P=(G-6*P*F)/(6*F) := by field_simp [hFpos.ne']
  rw [he,abs_div,abs_of_pos hFpos,div_le_iff₀ hFpos]
  exact hN.trans (by nlinarith [mul_nonneg (pow_nonneg hr 3) (sub_nonneg.2 HF)])

private theorem real_one_line_bound (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    |shiftedLineMomentRatio 1 a b 1-lineSeries 1 a b 1| ≤ (a+b)^3 := by
  let r := a+b
  have hr : 0≤r := add_nonneg ha hb
  have hC (c w : ℝ) (hc : 0≤c) (hcr : c≤r) (hw : 0<w) :
      |(-c)^3/(1+c)/w|≤r^3/w := by
    rw [abs_div,abs_div,abs_pow,abs_neg,abs_of_nonneg hc,
      abs_of_pos (by positivity : 0<1+c),abs_of_pos hw]
    apply div_le_div_of_nonneg_right _ hw.le
    apply (div_le_self (pow_nonneg hc 3) (by linarith : 1≤1+c)).trans
    exact pow_le_pow_left₀ hc hcr _
  have hA := hC a 15 ha (by dsimp [r]; linarith) (by norm_num)
  have hB := hC b 15 hb (by dsimp [r]; linarith) (by norm_num)
  have h := hC r 60 hr le_rfl (by norm_num)
  rw [shifted_line_exact_remainder 1 a b 1 (by norm_num) ha hb (by norm_num)]
  simp only [one_pow,one_mul]
  change |(-a)^3/(1+a)/15+(-b)^3/(1+b)/15+(-r)^3/(1+r)/60|≤r^3
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  linarith [pow_nonneg hr 3]

private theorem real_one_contrast_bound (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hsmall : a+b≤1/4) :
    |shiftedLineMomentRatio 1 a b 1-actualPhaseTwo 1 a b 1/(6*actualPhaseOne 1 a b 1) -
      (5*(a^2+b^2)-18*a*b)/360| ≤ 9*(a+b)^3 := by
  let P := phaseSeries 1 ((a+b)/2) ((a^2+b^2)/3+a*b/2) 1
  let L := lineSeries 1 a b 1
  let U := shiftedLineMomentRatio 1 a b 1
  let V := actualPhaseTwo 1 a b 1/(6*actualPhaseOne 1 a b 1)
  have hE : L-P=(5*(a^2+b^2)-18*a*b)/360 := by
    simpa [L,P] using
      (equal_gap_shifted_line_minus_phase_polynomial 1 a b 1 (by norm_num))
  change |U-V-_|≤_
  rw [← hE,show U-V-(L-P)=(U-L)-(V-P) by ring]
  have hA : |U-L|≤(a+b)^3 := real_one_line_bound a b ha hb
  have hB : |V-P|≤8*(a+b)^3 := real_one_phase_bound a b ha hb hsmall
  have H : |(U-L)-(V-P)|≤|U-L|+|V-P| := by
    rw [sub_eq_add_neg (U-L),← abs_neg (V-P)]
    exact abs_add_le _ _
  linarith

/-- Uniform dimensional remainder for the true measured pressure and
phase integrals, on nonnegative shifts at most one quarter of the gap. -/
theorem actual_weak_loading_cubic_bound (y a b : ℝ) (hy : 0<y)
    (ha : 0≤a) (hb : 0≤b) (hsmall : a+b≤y/4) :
    |shiftedLineMomentRatio y a b 1-actualPhaseTwo y a b 1/(6*actualPhaseOne y a b 1) -
      (5*(a^2+b^2)-18*a*b)/(360*y^3)| ≤ 9*(a+b)^3/y^4 := by
  let A := a/y
  let B := b/y
  have hA : 0≤A := div_nonneg ha hy.le
  have hB : 0≤B := div_nonneg hb hy.le
  have hs : A+B≤1/4 := by
    dsimp [A,B]
    rw [← add_div]
    exact (div_le_iff₀ hy).2 (by linarith)
  have hQ : actualPhaseTwo y a b 1/(6*actualPhaseOne y a b 1) =
      y⁻¹*(actualPhaseTwo 1 A B 1/(6*actualPhaseOne 1 A B 1)) := by
    rw [phaseOne_scale_actual y a b hy,phaseTwo_scale_actual y a b hy]
    change y⁻¹^2*actualPhaseTwo 1 A B 1/(6*(y⁻¹*actualPhaseOne 1 A B 1)) = _
    by_cases hF : actualPhaseOne 1 A B 1=0
    · simp [hF]
    field_simp [hy.ne',hF]
  have hC : (5*(a^2+b^2)-18*a*b)/(360*y^3) =
      y⁻¹*((5*(A^2+B^2)-18*A*B)/360) := by
    unfold A B
    field_simp [hy.ne']
  rw [lineRatio_scale_actual y a b hy,hQ,hC,
    ← mul_sub,← mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.2 hy.le)]
  have h := mul_le_mul_of_nonneg_left (real_one_contrast_bound A B hA hB hs) (inv_nonneg.2 hy.le)
  refine h.trans_eq ?_
  unfold A B
  field_simp [hy.ne']

/-- The same checked dimensional bound written entirely in the
literal pressure and phase inversely weighted integrals. -/
theorem actual_cut_integral_weak_loading_cubic_bound (y a b : ℝ)
    (hy : 0<y) (ha : 0≤a) (hb : 0≤b) (hsmall : a+b≤y/4) :
    |quartetMoment y a b 1 3/quartetMoment y a b 1 2 -
      actualPhaseTwo y a b 1/(6*actualPhaseOne y a b 1) -
      (5*(a^2+b^2)-18*a*b)/(360*y^3)| ≤ 9*(a+b)^3/y^4 := by
  rw [(true_quartet_static_and_moment_ratio y a b 1 hy ha hb zero_le_one).2]
  exact actual_weak_loading_cubic_bound y a b hy ha hb hsmall

#print axioms phaseOne_scale_actual
#print axioms phaseTwo_scale_actual
#print axioms lineRatio_scale_actual
#print axioms actual_weak_loading_cubic_bound
#print axioms actual_cut_integral_weak_loading_cubic_bound
end SAQG.Full.Dynamics.PressureLineMoments
