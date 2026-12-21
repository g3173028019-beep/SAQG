import Dynamics.RingLinePair

/-! The exact proper-time factor of the one-dimensional resolved kernel,
and the zero-winding Taylor moments of the manuscript's physical measure. -/
noncomputable section
open MeasureTheory Set
namespace SAQG.Full.Dynamics

theorem ring_resolved_pair_proper_time (d : ℝ) (hd : 0 < d) :
    (Real.pi/2)*(d^(3/2:ℝ))⁻¹ =
      Real.sqrt Real.pi*(∫ t, t^(1/2:ℝ)*Real.exp (-d*t) ∂ringTime) := by
  have ha : (3/2:ℝ)-1=1/2 := by norm_num
  have HG : Real.Gamma (3/2:ℝ) = (1/2)*Real.sqrt Real.pi := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=3/2) (r:=d) (by norm_num) hd
  rw [ha,HG] at hi
  unfold ringTime
  simp_rw [neg_mul]
  rw [hi, one_div d,Real.inv_rpow hd.le]
  calc
    _ = ((1/2)*Real.pi)*(d^(3/2:ℝ))⁻¹ := by ring
    _ = _ := by
      calc
        _ = ((1/2)*(Real.sqrt Real.pi)^2)*(d^(3/2:ℝ))⁻¹ := by rw [Real.sq_sqrt Real.pi_pos.le]
        _ = _ := by ring

theorem ring_zero_winding_moment (a : ℝ) (ha : 0 < a) (j : ℕ) :
    (∫ t, t^j*Real.exp (-a*t) ∂ringTime) = (j.factorial:ℝ)/a^(j+1) := by
  have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=((j+1:ℕ):ℝ)) (r:=a)
    (by positivity) ha
  have h1 : ((j+1:ℕ):ℝ)-1 = (j:ℝ) := by push_cast; ring
  have hg : Real.Gamma ((j+1:ℕ):ℝ) = (j.factorial:ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using Real.Gamma_nat_eq_factorial j
  rw [h1,hg,Real.rpow_natCast] at H
  rw [one_div a,inv_pow] at H
  unfold ringTime
  simpa only [Real.rpow_natCast,neg_mul,div_eq_mul_inv, mul_comm ((a^(j+1))⁻¹) (j.factorial:ℝ)] using H

#print axioms ring_resolved_pair_proper_time
#print axioms ring_zero_winding_moment
end SAQG.Full.Dynamics
