import Release.SpokeExtremizers
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! §34 ll.9104–9156: the actual common-direction angular readout.
The 16 term is obtained by differentiating the literal spin-four
azimuth, with correct normalization. A spin-two formation amplitude
cannot carry the opposite-helicity axial character. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped Topology Interval
namespace SAQG.Release.OriginalSpoke
open SAQG.Release.Angular SAQG.Release.SpokeExtremizers

def helicityPhase (k φ : ℝ) : ℂ := Complex.exp ((k:ℂ)*(φ:ℂ)*Complex.I)

theorem original_helicity_phase_derivative (k φ : ℝ) :
    HasDerivAt (helicityPhase k) (helicityPhase k φ*((k:ℂ)*Complex.I)) φ := by
  have B := ((Complex.ofRealCLM.hasDerivAt (x:=φ)).const_mul (k:ℂ)).mul_const Complex.I
  have C := B.cexp
  change HasDerivAt (fun x : ℝ=>Complex.exp ((k:ℂ)*(x:ℂ)*Complex.I))
    (Complex.exp ((k:ℂ)*(φ:ℂ)*Complex.I)*(((k:ℂ)*1)*Complex.I)) φ at C
  rw [mul_one] at C
  exact C

theorem original_helicity_phase_unit_norm (k φ : ℝ) :
    ‖helicityPhase k φ‖=1 := by
  unfold helicityPhase
  rw [←Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Formation with axial weight m: if its actual character comparison
agrees with incoming helicity difference four locally, the complex
formation amplitude vanishes unless m=4. -/
theorem original_spin_below_four_cannot_form_opposite_helicity
    (m : ℤ) (hm : m<4) (v : ℂ)
    (compare : (fun φ=>helicityPhase (m:ℝ) φ*v)=ᶠ[𝓝 (0:ℝ)]
      (fun φ=>helicityPhase 4 φ*v)) :
    v=0 := by
  have D := (original_helicity_phase_derivative (m:ℝ) 0).mul_const v
  have E := (original_helicity_phase_derivative (4:ℝ) 0).mul_const v
  have L := D.unique (E.congr_of_eventuallyEq compare)
  have non : ((m:ℝ):ℂ) - 4 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re (sub_eq_zero.mp h)
    have m4 : (m:ℝ)<4 := by exact_mod_cast hm
    norm_num at hr
    linarith
  have H : ((((m:ℝ):ℂ)-4)*Complex.I)*v=0 := by
    simp only [helicityPhase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul,Complex.ofReal_ofNat] at L
    linear_combination L
  exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero non Complex.I_ne_zero)

#print axioms original_helicity_phase_derivative
#print axioms original_helicity_phase_unit_norm
#print axioms original_spin_below_four_cannot_form_opposite_helicity
end SAQG.Release.OriginalSpoke
