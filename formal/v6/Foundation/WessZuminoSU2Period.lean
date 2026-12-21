import Foundation.WessZuminoSU2Axes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Module

/-! Exact WZ period of the genuinely embedded SU(2) block in Hopf
coordinates. The orientation is (θ, φ, ψ), with z = cos θ exp(iφ)
and w = sin θ exp(iψ). This evaluates the local trace three-form
on the actual chart, not a substituted volume formula. It does not
prove primitivity in H₃(SU(3)) or quantization of every period. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

noncomputable def hopfCoord (i : Fin 3) : Space3 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

noncomputable def hopfL : Space3 →L[ℝ] ℝ := (1/2:ℝ) • (hopfCoord 1 + hopfCoord 2)
noncomputable def hopfS : Space3 →L[ℝ] ℝ := (1/2:ℝ) • (hopfCoord 1 - hopfCoord 2)

noncomputable def hopfZ (f : Space3 →L[ℝ] ℝ) : SmoothSU3 Space3 :=
  hopfCircle hopfA hopfRotA_specialUnitary f

noncomputable def hopfY : SmoothSU3 Space3 :=
  hopfCircle hopfB hopfRotB_specialUnitary (hopfCoord 0)

noncomputable def hopfSU2 : SmoothSU3 Space3 :=
  smoothProduct (smoothProduct (hopfZ hopfL) hopfY) (hopfZ hopfS)

theorem hopfY_ad_inverse_B (x : Space3) : vectorAd (inverseGauge hopfY) x hopfB = hopfB := by
  have he := (hopfVel_left_right hopfB hopfB_axis (x 0)).1.trans
    (hopfVel_left_right hopfB hopfB_axis (x 0)).2.symm
  unfold vectorAd
  rw [inverseGauge_invField]
  change invField hopfY x * hopfB * hopfY.field x = hopfB
  change hopfB * hopfY.field x = hopfY.field x * hopfB at he
  rw [mul_assoc,he,← mul_assoc,invField_left,one_mul]

noncomputable def hopfAtilde (x : Space3) : Mat3 := vectorAd (inverseGauge hopfY) x hopfA

theorem hopfAtilde_explicit (x : Space3) :
    hopfAtilde x = (Real.cos (x 0)^2-Real.sin (x 0)^2) • hopfA +
      (2*Real.sin (x 0)*Real.cos (x 0)) • hopfC := by
  unfold hopfAtilde vectorAd
  rw [inverseGauge_invField]
  exact hopfRotB_conjugate_A (x 0)

noncomputable def hopfCurrents (x a : Space3) : Mat3 :=
  hopfL a • hopfAtilde x + hopfCoord 0 a • hopfB + hopfS a • hopfA

theorem hopfSU2_current (x a : Space3) : current hopfSU2 x a =
    vectorAd (inverseGauge (hopfZ hopfS)) x (hopfCurrents x a) := by
  unfold hopfSU2
  rw [current_smoothProduct,current_smoothProduct]
  change vectorAd (inverseGauge (hopfZ hopfS)) x
      (vectorAd (inverseGauge hopfY) x
        (current (hopfCircle hopfA hopfRotA_specialUnitary hopfL) x a +
          gaugeRightCurrent (hopfCircle hopfB hopfRotB_specialUnitary (hopfCoord 0)) x a) +
        gaugeRightCurrent (hopfCircle hopfA hopfRotA_specialUnitary hopfS) x a) = _
  rw [hopfCircle_current _ hopfA_axis,hopfCircle_rightCurrent _ hopfB_axis,
    hopfCircle_rightCurrent _ hopfA_axis,vectorAd_add (inverseGauge hopfY),
    vectorAd_smul (inverseGauge hopfY),vectorAd_smul (inverseGauge hopfY)]
  change vectorAd (inverseGauge (hopfZ hopfS)) x
    (hopfL a • hopfAtilde x + hopfCoord 0 a • vectorAd (inverseGauge hopfY) x hopfB +
      hopfS a • hopfA) = _
  rw [hopfY_ad_inverse_B]
  rfl

theorem hopfCurrents_theta (x : Space3) : hopfCurrents x (spaceBasis 0) = hopfB := by
  simp [hopfCurrents,hopfL,hopfS,hopfCoord,spaceBasis,Pi.single_apply]

theorem hopfCurrents_phi (x : Space3) :
    hopfCurrents x (spaceBasis 1) = (1/2:ℝ) • hopfAtilde x+(1/2:ℝ) • hopfA := by
  norm_num [hopfCurrents,hopfL,hopfS,hopfCoord,spaceBasis,Pi.single_apply]

theorem hopfCurrents_psi (x : Space3) :
    hopfCurrents x (spaceBasis 2) = (1/2:ℝ) • hopfAtilde x+(-1/2:ℝ) • hopfA := by
  norm_num [hopfCurrents,hopfL,hopfS,hopfCoord,spaceBasis,Pi.single_apply]

theorem hopfMixed_comm (M N : Mat3) :
    comm ((1/2:ℝ) • M+(1/2:ℝ) • N) ((1/2:ℝ) • M+(-1/2:ℝ) • N) =
      (-1/2:ℝ) • comm M N := by
  unfold comm
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,smul_sub]
  module

theorem hopfAtilde_comm_A (x : Space3) :
    comm (hopfAtilde x) hopfA = (4*Real.sin (x 0)*Real.cos (x 0)) • hopfB := by
  rw [hopfAtilde_explicit]
  have h (r s : ℝ) : comm (r • hopfA+s • hopfC) hopfA = s • comm hopfC hopfA := by
    unfold comm
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub]
    abel
  rw [h,hopfCA_comm,smul_smul]
  congr 1
  ring

theorem hopfSU2_cubeDensity (x : Space3) :
    (cubeDensity hopfSU2 (spaceBasis 0) (spaceBasis 1) (spaceBasis 2) x).re =
      12*Real.sin (x 0)*Real.cos (x 0) := by
  unfold cubeDensity
  rw [hopfSU2_current,hopfSU2_current,hopfSU2_current,traceWedgeCube_vectorAd,
    hopfCurrents_theta,hopfCurrents_phi,hopfCurrents_psi,traceWedgeCube_eq]
  unfold cartan
  rw [hopfMixed_comm,hopfAtilde_comm_A,smul_smul,mul_smul_comm,hopfB_axis.1,smul_neg,
    Matrix.trace_neg,Matrix.trace_smul,hopfP_trace,Complex.mul_re,Complex.neg_re,Complex.smul_re]
  norm_num [Complex.real_smul]
  ring

noncomputable def hopfPeriod (U : SmoothSU3 Space3) (a b c : Space3) : ℝ :=
  ∫ θ in 0..(Real.pi/2), ∫ φ in 0..(2*Real.pi), ∫ ψ in 0..(2*Real.pi),
    (cubeDensity U a b c ![θ,φ,ψ]).re

theorem hopfSU2_unnormalized_period :
    hopfPeriod hopfSU2 (spaceBasis 0) (spaceBasis 1) (spaceBasis 2) = 24*Real.pi^2 := by
  unfold hopfPeriod
  simp only [hopfSU2_cubeDensity, Matrix.cons_val_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have he (θ : ℝ) : (2*Real.pi) * ((2*Real.pi) * (12*Real.sin θ*Real.cos θ)) =
      (48*Real.pi^2) * (Real.sin θ*Real.cos θ) := by ring
  simp only [he,intervalIntegral.integral_const_mul,integral_sin_mul_cos₁,
    Real.sin_pi_div_two,Real.sin_zero]
  ring

theorem hopfSU2_unnormalized_period_reverse :
    hopfPeriod hopfSU2 (spaceBasis 0) (spaceBasis 2) (spaceBasis 1) = -(24*Real.pi^2) := by
  rw [← hopfSU2_unnormalized_period]
  unfold hopfPeriod cubeDensity
  simp only [traceWedgeCube_eq,cartan_swap_right
    (current hopfSU2 _ (spaceBasis 0)) (current hopfSU2 _ (spaceBasis 2))
      (current hopfSU2 _ (spaceBasis 1)),mul_neg,Complex.neg_re,intervalIntegral.integral_neg]

theorem hopfSU2_standardWZ_normalization :
    hopfPeriod hopfSU2 (spaceBasis 0) (spaceBasis 1) (spaceBasis 2)/(12*Real.pi) = 2*Real.pi := by
  rw [hopfSU2_unnormalized_period]
  field_simp [Real.pi_ne_zero]
  norm_num

end SAQG.Foundation.WessZumino
