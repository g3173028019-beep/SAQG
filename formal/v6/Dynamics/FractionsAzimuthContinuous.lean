import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The incorrect isotropic-direction preparation in §19 uses the
unscaled transverse projection. With the physical uniform azimuth
conditional on S, its actual integral is 2 S²(1−S)², not the planar
calibration 1/8. The polar conditional law is stated by the integral. -/
namespace SAQG.Full.Dynamics.Fractions

theorem actual_uniform_azimuth_second_shear :
    (∫ θ in (0:ℝ)..(2*Real.pi),(Real.cos θ*Real.sin θ)^2)/(2*Real.pi)=1/8 := by
  have he (θ : ℝ) : (Real.cos θ*Real.sin θ)^2=(Real.sin θ)^2*(Real.cos θ)^2 := by ring
  have h4 : Real.sin (4*(2*Real.pi))=0 := by
    rw [show 4*(2*Real.pi)=((8:ℕ):ℝ)*Real.pi by push_cast; ring,Real.sin_nat_mul_pi]
  simp_rw [he]
  rw [integral_sin_sq_mul_cos_sq,h4,mul_zero,Real.sin_zero,sub_zero,sub_zero,
    zero_div,sub_zero,div_div,mul_comm (8:ℝ) (2*Real.pi),←div_div,
    div_self (by positivity : (2:ℝ)*Real.pi≠0)]

theorem actual_isotropic_unscaled_transverse_conditional (S : ℝ) :
    (∫ θ in (0:ℝ)..(2*Real.pi),
      ((1-(2*S-1)^2)*(Real.cos θ*Real.sin θ))^2)/(2*Real.pi)=2*S^2*(1-S)^2 := by
  have he (θ : ℝ) : ((1-(2*S-1)^2)*(Real.cos θ*Real.sin θ))^2=
      (1-(2*S-1)^2)^2*(Real.cos θ*Real.sin θ)^2 := mul_pow _ _ _
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,mul_div_assoc,actual_uniform_azimuth_second_shear]
  ring

#print axioms actual_uniform_azimuth_second_shear
#print axioms actual_isotropic_unscaled_transverse_conditional
end SAQG.Full.Dynamics.Fractions
