import Dynamics.RingKineticRapidity
import Dynamics.RingSeamImages

/-! Scalar/Majorana logarithmic-length kinetic images. The mass is
held proper and fixed while the coordinate circle is fixed. The
positive spectral weights are the manuscript's oscillator/Dirac
transition readout. The local Euler subtraction is a separate
physical prescription; the formulas here do not impose it on a
material actuator or treat it as a stability condition. -/
noncomputable section
open MeasureTheory Set Filter
namespace SAQG.Full.Dynamics

def kineticPairHeat (m : ℝ) (hm : 0 < m) : PositiveRingHeat :=
  pointRingHeat (m^2) (m^2) (pow_pos hm _) le_rfl

def kineticScalarHeat (m : ℝ) (hm : 0 < m) : PositiveRingHeat where
  H := fun t => t*Real.exp (-m^2*t)
  measurable := by fun_prop
  amplitude := 2/m^2
  gap := m^2/2
  amplitude_pos := by positivity
  gap_pos := by positivity
  bounds := fun t ht => by
    constructor
    · exact mul_pos ht (Real.exp_pos _)
    let s := m^2/2*t
    have hs : s ≤ Real.exp s := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp s)
    have hb : s*Real.exp (-s) ≤ 1 := calc
      _ ≤ Real.exp s*Real.exp (-s) := mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    have H : t*Real.exp (-s) ≤ 2/m^2 := by
      apply (le_div_iff₀ (pow_pos hm 2)).2
      calc
        _ = 2*(s*Real.exp (-s)) := by unfold s; ring
        _ ≤ 2 := by linarith
    calc
      _ = (t*Real.exp (-s))*Real.exp (-s) := by
        rw [mul_assoc,← Real.exp_add]
        congr 1
        apply congrArg Real.exp
        unfold s
        ring
      _ ≤ (2/m^2)*Real.exp (-s) := mul_le_mul_of_nonneg_right H (Real.exp_pos _).le
      _ = _ := by congr 1; apply congrArg Real.exp; unfold s; ring

def kineticPairImage (m : ℝ) (hm : 0 < m) (w : ℤ) (l : ℝ) : ℝ :=
  (m^2/(8*Real.pi))*ringImage (kineticPairHeat m hm) w l

def kineticScalarImage (m : ℝ) (hm : 0 < m) (w : ℤ) (l : ℝ) : ℝ :=
  (m^4/(12*Real.pi))*ringImage (kineticScalarHeat m hm) w l

def kineticMajoranaImage (m : ℝ) (hm : 0 < m) (w : ℤ) (l : ℝ) : ℝ :=
  kineticPairImage m hm w l-kineticScalarImage m hm w l

def kineticWindingDistance (w : ℤ) (l : ℝ) : ℝ := |(w:ℝ)| * l

private theorem kineticWindingDistance_pos (w : ℤ) (l : ℝ) (hl : 0 < l) (hw : w ≠ 0) :
    0 < kineticWindingDistance w l :=
  mul_pos (abs_pos.2 (by exact_mod_cast hw : (w:ℝ) ≠ 0)) hl

private theorem kineticWindingDistance_sq (w : ℤ) (l : ℝ) :
    kineticWindingDistance w l ^2 = ((w:ℝ)*l)^2 := by
  unfold kineticWindingDistance
  simp only [mul_pow,sq_abs]

private theorem kineticPairImage_proper (m : ℝ) (hm : 0 < m) (w : ℤ) (l : ℝ) :
    kineticPairImage m hm w l =
      m^2/(8*Real.pi)*(∫ t, t^0*Real.exp (-m^2*t-(kineticWindingDistance w l)^2/(4*t)) ∂ringTime) := by
  unfold kineticPairImage ringImage ringImageBody kineticPairHeat pointRingHeat ringRadius
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [kineticWindingDistance_sq,pow_zero,one_mul,← Real.exp_add,sub_eq_add_neg]

private theorem kineticScalarImage_proper (m : ℝ) (hm : 0 < m) (w : ℤ) (l : ℝ) :
    kineticScalarImage m hm w l =
      m^4/(12*Real.pi)*(∫ t, t^1*Real.exp (-m^2*t-(kineticWindingDistance w l)^2/(4*t)) ∂ringTime) := by
  unfold kineticScalarImage ringImage ringImageBody kineticScalarHeat ringRadius
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [kineticWindingDistance_sq,pow_one,mul_assoc,← Real.exp_add,sub_eq_add_neg]

theorem kineticPairImage_KOne (m : ℝ) (hm : 0 < m) (w : ℤ) (l : ℝ)
    (hl : 0 < l) (hw : w ≠ 0) :
    let v := m*kineticWindingDistance w l
    kineticPairImage m hm w l = v*windingKOrder 1 v/(8*Real.pi) := by
  intro v
  rw [kineticPairImage_proper,kineticProper_KOrder 0 (m^2) _ (pow_pos hm _)
    (kineticWindingDistance_pos w l hl hw),Real.sqrt_sq hm.le]
  unfold v
  norm_num
  rw [mul_comm (kineticWindingDistance w l) m]
  field_simp [hm.ne']

theorem kineticScalarImage_KTwo (m : ℝ) (hm : 0 < m) (w : ℤ) (l : ℝ)
    (hl : 0 < l) (hw : w ≠ 0) :
    let v := m*kineticWindingDistance w l
    kineticScalarImage m hm w l = v^2*windingKOrder 2 v/(24*Real.pi) := by
  intro v
  rw [kineticScalarImage_proper,kineticProper_KOrder 1 (m^2) _ (pow_pos hm _)
    (kineticWindingDistance_pos w l hl hw),Real.sqrt_sq hm.le]
  unfold v
  norm_num
  rw [mul_comm (kineticWindingDistance w l) m]
  field_simp [hm.ne']
  ring

theorem kineticMajoranaImage_KOne_KTwo (m : ℝ) (hm : 0 < m) (w : ℤ) (l : ℝ)
    (hl : 0 < l) (hw : w ≠ 0) :
    let v := m*kineticWindingDistance w l
    kineticMajoranaImage m hm w l =
      v*windingKOrder 1 v/(8*Real.pi)-v^2*windingKOrder 2 v/(24*Real.pi) := by
  intro v
  unfold kineticMajoranaImage v
  rw [kineticPairImage_KOne m hm w l hl hw,kineticScalarImage_KTwo m hm w l hl hw]

theorem kineticPairImage_positive (m : ℝ) (hm : 0 < m) (w : ℤ) (l : ℝ)
    (hl : 0 < l) : 0 < kineticPairImage m hm w l :=
  mul_pos (by positivity) (ringImage_pos (kineticPairHeat m hm) w l hl)

theorem kineticScalarImage_positive (m : ℝ) (hm : 0 < m) (w : ℤ) (l : ℝ)
    (hl : 0 < l) : 0 < kineticScalarImage m hm w l :=
  mul_pos (by positivity) (ringImage_pos (kineticScalarHeat m hm) w l hl)

theorem kineticPairImage_zero (m : ℝ) (hm : 0 < m) (l : ℝ) :
    kineticPairImage m hm 0 l = 1/(8*Real.pi) := by
  rw [kineticPairImage_proper]
  simp only [kineticWindingDistance,Int.cast_zero,abs_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
    zero_div,sub_zero,pow_zero,one_mul]
  have H := integral_exp_mul_Ioi (a:= -m^2) (by nlinarith [pow_pos hm 2]) (0:ℝ)
  have H' : (∫ t, Real.exp (-m^2*t) ∂ringTime) = 1/m^2 := by
    unfold ringTime
    rw [H,mul_zero,Real.exp_zero]
    ring
  rw [H']
  field_simp [hm.ne']

theorem kineticScalarImage_zero (m : ℝ) (hm : 0 < m) (l : ℝ) :
    kineticScalarImage m hm 0 l = 1/(12*Real.pi) := by
  rw [kineticScalarImage_proper]
  simp only [kineticWindingDistance,Int.cast_zero,abs_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
    zero_div,sub_zero,pow_one]
  have hΓ : Real.Gamma 2 = 1 := by simp
  have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=m^2) (by norm_num) (pow_pos hm _)
  simp only [show (2:ℝ)-1=(1:ℝ) by norm_num,Real.rpow_one,hΓ,mul_one,Real.rpow_two] at H
  unfold ringTime
  simp only [neg_mul]
  rw [H]
  field_simp [hm.ne']

theorem kineticMajoranaImage_zero (m : ℝ) (hm : 0 < m) (l : ℝ) :
    kineticMajoranaImage m hm 0 l = 1/(24*Real.pi) := by
  rw [kineticMajoranaImage,kineticPairImage_zero,kineticScalarImage_zero]
  ring

#print axioms kineticScalarImage_KTwo
#print axioms kineticMajoranaImage_KOne_KTwo
#print axioms kineticScalarImage_zero
#print axioms kineticMajoranaImage_zero
end SAQG.Full.Dynamics
