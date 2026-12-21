import Release.OriginalSpokePhase

/-! Literal polar coordinate fields in the original common-spoke test. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
open SAQG.Release.SpokeExtremizers
namespace SAQG.Release.OriginalSpoke

def commonDirection (h : ℝ→ℂ) (μ : ℝ) (_φ : ℝ) : ℂ := h μ

def commonDirectionCrossed (η : ℂ) (h : ℝ→ℂ) (μ φ : ℝ) : ℂ :=
  η*helicityPhase 4 φ*h μ

theorem original_spoke_crossed_polar_derivative
    (η : ℂ) (h : ℝ→ℂ) (μ φ : ℝ) (dh : DifferentiableAt ℝ h μ) :
    HasDerivAt (fun x=>commonDirectionCrossed η h x φ)
      (η*helicityPhase 4 φ*deriv h μ) μ :=
  dh.hasDerivAt.const_mul _

theorem original_spoke_crossed_azimuth_derivative
    (η : ℂ) (h : ℝ→ℂ) (μ φ : ℝ) :
    HasDerivAt (commonDirectionCrossed η h μ)
      (η*(helicityPhase 4 φ*((4:ℂ)*Complex.I))*h μ) φ :=
  (((original_helicity_phase_derivative 4 φ).const_mul η).mul_const (h μ))

#print axioms original_spoke_crossed_polar_derivative
#print axioms original_spoke_crossed_azimuth_derivative
end SAQG.Release.OriginalSpoke
