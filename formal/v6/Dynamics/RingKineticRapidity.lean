import Dynamics.RingBessel
import Dynamics.RingSqrtScalar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! The true positive-mass proper-time images in len:images. An
integer-order K uses its whole-line rapidity representation. The
change of variables is t = d exp(u)/(2√y) with actual Lebesgue
measure on the proper-time half-line, not a formal contour. -/
noncomputable section
open MeasureTheory Set Filter
namespace SAQG.Full.Dynamics

/-- Whole-line representation of Kν. Replacing exp(νu) by cosh(νu)
gives the same value since the remaining factor is even. -/
def windingKOrder (n : ℕ) (z : ℝ) : ℝ :=
  (1/2)*∫ u : ℝ, Real.exp ((n:ℝ)*u)*Real.exp (-z*Real.cosh u)

theorem windingKOrder_zero (z : ℝ) : windingKOrder 0 z = windingKZero z := by
  simp [windingKOrder,windingKZero]

private def kineticProperBody (j : ℕ) (y d t : ℝ) : ℝ :=
  t^j*Real.exp (-y*t-d^2/(4*t))

private theorem kineticProperBody_integrable (j : ℕ) (y d : ℝ) (hy : 0 < y) :
    Integrable (kineticProperBody j y d) ringTime := by
  have hG := scaledGamma_integrable ((j:ℝ)+1) y (by positivity) hy
  rw [show (j:ℝ)+1-1 = (j:ℝ) by ring] at hG
  refine hG.mono' ((by unfold kineticProperBody; fun_prop : Measurable _).aestronglyMeasurable) ?_
  filter_upwards [ringTime_ae] with t ht
  unfold kineticProperBody
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le),
    Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le _)
  apply Real.exp_le_exp.mpr
  rw [neg_mul]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) ht.le))

private theorem kineticProperBody_integral_pos (j : ℕ) (y d : ℝ) (hy : 0 < y) :
    0 < ∫ t, kineticProperBody j y d t ∂ringTime := by
  have hp : ∀ᵐ t ∂ringTime, 0 < kineticProperBody j y d t := by
    filter_upwards [ringTime_ae] with t ht
    exact mul_pos (pow_pos ht _) (Real.exp_pos _)
  have hS : Function.support (kineticProperBody j y d) =ᵐ[ringTime] univ := by
    filter_upwards [hp] with t ht
    simp [Function.mem_support,ht.ne']
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h => h.le))
    (kineticProperBody_integrable j y d hy)).2
  rw [measure_congr hS,ringTime,Measure.restrict_apply_univ,Real.volume_Ioi]
  simp

theorem kineticProper_KOrder (j : ℕ) (y d : ℝ) (hy : 0 < y) (hd : 0 < d) :
    (∫ t, t^j*Real.exp (-y*t-d^2/(4*t)) ∂ringTime) =
      2*(d/(2*Real.sqrt y))^(j+1)*windingKOrder (j+1) (d*Real.sqrt y) := by
  let b := d/(2*Real.sqrt y)
  let F := kineticProperBody j y d
  let G := fun u : ℝ => Real.exp (((j+1:ℕ):ℝ)*u)*Real.exp (-(d*Real.sqrt y)*Real.cosh u)
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have hb : 0 < b := by unfold b; positivity
  have hcoef₁ : y*b = d*Real.sqrt y/2 := by
    unfold b
    have hs := Real.sq_sqrt hy.le
    field_simp
    nlinarith
  have hcoef₂ : d^2/(4*b) = d*Real.sqrt y/2 := by
    unfold b
    field_simp
    ring
  have hbscale := (integral_comp_mul_left_Ioi' F 0 hb).symm
  change (∫ t, F t ∂ringTime) = 2*b^(j+1)*windingKOrder (j+1) (d*Real.sqrt y)
  calc
    _ = b * ∫ t in Ioi 0, F (b*t) := by
      simpa only [ringTime,smul_eq_mul,mul_zero] using hbscale
    _ = b^(j+1) * ∫ t in Ioi 0, t⁻¹ * G (Real.log t) := by
      rw [← integral_const_mul,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      have hExp : -y*(b*t)-d^2/(4*(b*t)) = -(d*Real.sqrt y)*Real.cosh (Real.log t) := by
        rw [Real.cosh_eq,Real.exp_neg,Real.exp_log ht']
        rw [show d^2/(4*(b*t)) = (d^2/(4*b))/t by ring]
        rw [show -y*(b*t) = -(y*b)*t by ring,hcoef₁,hcoef₂]
        ring
      unfold F kineticProperBody G
      dsimp only
      rw [hExp,Real.exp_natCast_mul,Real.exp_log ht',mul_pow,pow_succ t,pow_succ b]
      have hInv : t⁻¹*t=1 := inv_mul_cancel₀ ht'.ne'
      calc
        _ = (b^j*b)*(t^j*Real.exp (-(d*Real.sqrt y)*Real.cosh (Real.log t))) := by ring
        _ = _ := by
          rw [show t⁻¹*(t^j*t*Real.exp (-(d*Real.sqrt y)*Real.cosh (Real.log t))) =
            (t⁻¹*t)*(t^j*Real.exp (-(d*Real.sqrt y)*Real.cosh (Real.log t))) by ring, hInv, one_mul]
    _ = _ := by
      have H := integral_comp_log_Ioi_zero G
      rw [show (∫ t in Ioi 0, t⁻¹ * G (Real.log t)) = ∫ u, G u by simpa only [smul_eq_mul] using H]
      unfold windingKOrder G
      ring

theorem windingKOne_pos (z : ℝ) (hz : 0 < z) : 0 < windingKOrder 1 z := by
  have h := kineticProperBody_integral_pos 0 1 z zero_lt_one
  change 0 < (∫ t, t^0*Real.exp (-1*t-z^2/(4*t)) ∂ringTime) at h
  rw [kineticProper_KOrder 0 1 z zero_lt_one hz] at h
  simp only [Real.sqrt_one,mul_one,Nat.zero_add,pow_one] at h
  exact pos_of_mul_pos_right h (mul_nonneg (by norm_num) (div_nonneg hz.le (by norm_num)))

theorem windingKTwo_pos (z : ℝ) (hz : 0 < z) : 0 < windingKOrder 2 z := by
  have h := kineticProperBody_integral_pos 1 1 z zero_lt_one
  change 0 < (∫ t, t^1*Real.exp (-1*t-z^2/(4*t)) ∂ringTime) at h
  rw [kineticProper_KOrder 1 1 z zero_lt_one hz] at h
  simp only [Real.sqrt_one,mul_one,show (1+1:ℕ)=2 by decide] at h
  exact pos_of_mul_pos_right h (mul_nonneg (by norm_num) (sq_nonneg _))

#print axioms kineticProper_KOrder
#print axioms windingKOne_pos
#print axioms windingKTwo_pos
end SAQG.Full.Dynamics
