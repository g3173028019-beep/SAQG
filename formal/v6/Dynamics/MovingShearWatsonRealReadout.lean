import Dynamics.MovingShearWatsonLimit
import Dynamics.MovingShearWatsonSine

noncomputable section
open MeasureTheory Set Filter Topology Asymptotics
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace SAQG.Full.Dynamics.Section30.Watson

def realMomentScale (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, ((j:ℝ)+1/2)
def phaseAngle (n : ℕ) : ℝ := (n:ℝ)*(Real.pi/2)+Real.pi/4

theorem printed_complex_real_im (n : ℕ) (ω T c : ℝ) :
    (phase T ω * (((c:ℂ)*momentScale n*(Real.sqrt Real.pi:ℂ)*printedPhase n)*
       ((T^(-(n:ℝ)-1/2):ℝ):ℂ))).im =
      (c*realMomentScale n*Real.sqrt Real.pi*T^(-(n:ℝ)-1/2))*Real.sin (ω*T+phaseAngle n) := by
  have hS : momentScale n=(realMomentScale n:ℂ) := by
    unfold momentScale realMomentScale
    push_cast
    norm_num
  rw [hS]
  have ha : phase T ω*printedPhase n=Complex.exp (((ω*T+phaseAngle n:ℝ):ℂ)*Complex.I) := by
    unfold phase printedPhase phaseAngle carrier
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  have hb : phase T ω * ((c:ℂ)*(realMomentScale n:ℂ)*(Real.sqrt Real.pi:ℂ)*printedPhase n*
    ((T^(-(n:ℝ)-1/2):ℝ):ℂ)) =
    ((c*realMomentScale n*Real.sqrt Real.pi*T^(-(n:ℝ)-1/2):ℝ):ℂ)*
    (phase T ω*printedPhase n) := by push_cast; ring
  have he (y : ℝ) : Complex.exp ((y:ℂ)*Complex.I) =
      (Real.cos y:ℂ)+(Real.sin y:ℂ)*Complex.I := by
    rw [Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  rw [hb,ha,he]
  simp only [Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,zero_add,add_zero,mul_one]

theorem physical_sine_asymptotic_from_complex (n : ℕ) (ω c : ℝ) (A : ℝ → ℝ)
    (hI : ∀ T>0, IntegrableOn (fun x => (A x:ℂ)*phase T x) (Ioi 0))
    (h : (fun T : ℝ => oscillatoryHalfline T 0 (fun x => (A x:ℂ)) -
      (c:ℂ)*momentScale n*(Real.sqrt Real.pi:ℂ)*printedPhase n*
        ((T^(-(n:ℝ)-1/2):ℝ):ℂ))
      =O[atTop] (fun T : ℝ => T^(-(n:ℝ)-3/2))) :
    (fun T : ℝ => (∫ x in Ioi (0:ℝ), A x*Real.sin ((ω+x)*T)) -
      (c*realMomentScale n*Real.sqrt Real.pi*T^(-(n:ℝ)-1/2))*Real.sin (ω*T+phaseAngle n))
      =O[atTop] (fun T : ℝ => T^(-(n:ℝ)-3/2)) := by
  refine (real_imag_preserves_oscillatory_error ω h).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [mul_sub,Complex.sub_im,real_sine_from_complex_halfline T ω A (hI T hT)]
  rw [←printed_complex_real_im n ω T c]

theorem five_halves_readout :
    realMomentScale 2 * Real.sqrt Real.pi = Real.Gamma (5/2) ∧ phaseAngle 2 = 5*Real.pi/4 := by
  rw [gamma_five_halves]
  constructor
  · unfold realMomentScale
    norm_num [Finset.prod_range_succ]
  · unfold phaseAngle
    norm_num
    ring

theorem seven_halves_readout :
    realMomentScale 3 * Real.sqrt Real.pi = Real.Gamma (7/2) ∧ phaseAngle 3 = 7*Real.pi/4 := by
  rw [gamma_seven_halves]
  constructor
  · unfold realMomentScale
    norm_num [Finset.prod_range_succ]
  · unfold phaseAngle
    norm_num
    ring

#print axioms printed_complex_real_im
#print axioms physical_sine_asymptotic_from_complex
#print axioms five_halves_readout
#print axioms seven_halves_readout
end SAQG.Full.Dynamics.Section30.Watson
