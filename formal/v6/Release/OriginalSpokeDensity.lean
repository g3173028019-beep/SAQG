import Release.OriginalSpokePolar

/-! The exact angular-gradient readout of the two actual polar fields. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace SAQG.Release.OriginalSpoke
open SAQG.Release.SpokeExtremizers
attribute [local irreducible] helicityPhase

def sphereAxialGradientDensity (f : ℝ→ℝ→ℂ) (μ φ : ℝ) : ℝ :=
  (w μ*‖deriv (fun x=>f x φ) μ‖^2+
    ‖deriv (f μ) φ‖^2/w μ)/2

private theorem angular_identity_numeric (s a b c : ℝ) :
    s*b^2/2+(s*(a*b)^2+(a*4*c)^2/s)/2-21*(a*c)^2/2 =
      ((1+a^2)*s*b^2+(16*a^2/s-21*a^2)*c^2)/2 := by ring

theorem original_common_spoke_spherical_angular_density
    (η : ℂ) (h : ℝ→ℂ) (μ φ : ℝ) (dh : DifferentiableAt ℝ h μ) :
    sphereAxialGradientDensity (commonDirection h) μ φ+
    sphereAxialGradientDensity (commonDirectionCrossed η h) μ φ-
      21*‖commonDirectionCrossed η h μ φ‖^2/2 =
    ((1+‖η‖^2)*w μ*‖deriv h μ‖^2+(16*‖η‖^2/w μ-21*‖η‖^2)*‖h μ‖^2)/2 := by
  have N := original_helicity_phase_unit_norm 4 φ
  have X : ‖deriv (fun x=>commonDirectionCrossed η h x φ) μ‖=‖η‖*‖deriv h μ‖ := by
    rw [(original_spoke_crossed_polar_derivative η h μ φ dh).deriv,norm_mul,norm_mul,N,mul_one]
  have n4 : ‖(4:ℂ)‖=4 := Complex.norm_ofNat 4
  have Y : ‖deriv (commonDirectionCrossed η h μ) φ‖=‖η‖*4*‖h μ‖ := by
    rw [(original_spoke_crossed_azimuth_derivative η h μ φ).deriv]
    simp only [norm_mul,N,n4,Complex.norm_I,mul_one,one_mul]
  have H : ‖commonDirectionCrossed η h μ φ‖=‖η‖*‖h μ‖ := by
    unfold commonDirectionCrossed
    simp only [norm_mul,N,mul_one]
  have K : deriv (commonDirection h μ) φ=0 := deriv_const _ _
  unfold sphereAxialGradientDensity
  rw [X,Y,H,K]
  simp only [commonDirection,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero]
  exact angular_identity_numeric (w μ) ‖η‖ ‖deriv h μ‖ ‖h μ‖

#print axioms original_common_spoke_spherical_angular_density
end SAQG.Release.OriginalSpoke
