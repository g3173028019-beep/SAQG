import Dynamics.RingKineticRapidity

/-! At fixed nonzero winding distance the scalar K₂ proper-time
integral is the actual negative squared-mass derivative of the
pair K₁ integral. Local integrable domination is explicit. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SAQG.Full.Dynamics

def kineticMassImage (y d : ℝ) : ℝ :=
  ∫ t, Real.exp (-y*t-d^2/(4*t)) ∂ringTime

def kineticMassImageFirst (y d : ℝ) : ℝ :=
  ∫ t, t*Real.exp (-y*t-d^2/(4*t)) ∂ringTime

theorem kineticMassImage_hasDerivAt (y d : ℝ) (hy : 0 < y) :
    HasDerivAt (fun s => kineticMassImage s d) (-kineticMassImageFirst y d) y := by
  let F := fun s t : ℝ => Real.exp (-s*t-d^2/(4*t))
  let F' := fun s t : ℝ => -(t*F s t)
  have hF (s : ℝ) : Measurable (F s) := by unfold F; fun_prop
  have hF' (s : ℝ) : Measurable (F' s) := by unfold F' F; fun_prop
  have hI : Integrable (F y) ringTime := by
    have H := scaledGamma_integrable 1 y zero_lt_one hy
    rw [show (1:ℝ)-1=0 by norm_num] at H
    simp only [Real.rpow_zero,one_mul] at H
    apply H.mono' (hF y).aestronglyMeasurable
    filter_upwards [ringTime_ae] with t ht
    unfold F
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    rw [neg_mul]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) ht.le))
  have hB : Integrable (fun t : ℝ => t*Real.exp (-(y/2*t))) ringTime := by
    have H := scaledGamma_integrable 2 (y/2) (by norm_num) (by positivity)
    simpa only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one] using H
  have HD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=ringTime) (F:=F) (F':=F') (s:=Ioi (y/2)) (bound:=fun t => t*Real.exp (-(y/2*t)))
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall (fun s => (hF s).aestronglyMeasurable))
    hI (hF' y).aestronglyMeasurable (by
      filter_upwards [ringTime_ae] with t ht
      intro s hs
      have hs' : y/2 < s := hs
      unfold F' F
      rw [norm_neg,Real.norm_of_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)]
      apply mul_le_mul_of_nonneg_left _ ht.le
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hs'.le ht.le
      rw [neg_mul]
      linarith [div_nonneg (sq_nonneg d) (mul_nonneg (by norm_num : (0:ℝ)≤4) ht.le)]) hB (by
      filter_upwards [ringTime_ae] with t ht
      intro s hs
      have HK := (((hasDerivAt_id s).mul_const (-t)).sub_const (d^2/(4*t))).exp
      convert HK using 1
      · funext u
        simp only [F,id_eq]
        apply congrArg Real.exp
        ring
      · simp only [F,F',id_eq,one_mul]
        ring_nf)).2
  change HasDerivAt (fun s => ∫ t, F s t ∂ringTime) (-∫ t, t*F y t ∂ringTime) y
  rw [← integral_neg]
  exact HD

theorem kineticMassImage_KOne (m d : ℝ) (hm : 0 < m) (hd : 0 < d) :
    kineticMassImage (m^2) d = (d/m)*windingKOrder 1 (m*d) := by
  have H := kineticProper_KOrder 0 (m^2) d (pow_pos hm _) hd
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one,Real.sqrt_sq hm.le] at H
  unfold kineticMassImage
  rw [H,mul_comm m d]
  ring

theorem kineticMassImage_hasDerivAt_KTwo (m d : ℝ) (hm : 0 < m) (hd : 0 < d) :
    HasDerivAt (fun s => kineticMassImage s d)
      (-2*(d/(2*m))^2*windingKOrder 2 (m*d)) (m^2) := by
  have H := kineticProper_KOrder 1 (m^2) d (pow_pos hm _) hd
  have HD := kineticMassImage_hasDerivAt (m^2) d (pow_pos hm _)
  simp only [pow_one,Real.sqrt_sq hm.le] at H
  rw [kineticMassImageFirst,H,mul_comm d m] at HD
  convert HD using 1
  ring

theorem kineticMassImage_deriv_negative (m d : ℝ) (hm : 0 < m) (hd : 0 < d) :
    deriv (fun s => kineticMassImage s d) (m^2) < 0 := by
  rw [(kineticMassImage_hasDerivAt_KTwo m d hm hd).deriv]
  have hK := windingKTwo_pos (m*d) (mul_pos hm hd)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
    (pow_pos (div_pos hd (mul_pos (by norm_num) hm)) 2)) hK

#print axioms kineticMassImage_hasDerivAt
#print axioms kineticMassImage_hasDerivAt_KTwo
end SAQG.Full.Dynamics
