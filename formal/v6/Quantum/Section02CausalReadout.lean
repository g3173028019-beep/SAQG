import Quantum.Section02PhysicalCollar
import Quantum.Section02RecordCoherence

/-! Literal phase-sensitive left-port detection after the common
return. A fixed coherent reference converts the actual remote phase
into different probabilities only after the full round trip. -/
noncomputable section
set_option autoImplicit false
namespace SAQG.Quantum.Section02

def actualLeftReferenceReadout (r : ℂ) (n : ℕ) : ℝ :=
  ‖(1+((directedPhysicalCollarStep r).path (physicalLeftInput 1) n).1.1)/2‖^2

theorem original_actual_left_readout_respects_roundtrip (r s : ℂ) :
    ∀ n<4, actualLeftReferenceReadout r n=actualLeftReferenceReadout s n := by
  intro n hn
  unfold actualLeftReferenceReadout
  exact congrArg (fun z : ℂ=>‖(1+z)/2‖^2)
    ((original_distant_termination_returns_only_after_flight r s 1).1 n hn)

theorem original_actual_reflector_phase_changes_detected_probability :
    actualLeftReferenceReadout 1 4=1 ∧ actualLeftReferenceReadout (-1) 4=0 := by
  constructor
  · unfold actualLeftReferenceReadout
    have h : ((directedPhysicalCollarStep 1).path (physicalLeftInput 1) 4).1.1=1 := by
      simp [CollarStep.path,physicalLeftInput]
    rw [h,show (1:ℂ)+1=2 by norm_num,div_self (by norm_num : (2:ℂ)≠0),norm_one,one_pow]
  · unfold actualLeftReferenceReadout
    have h : ((directedPhysicalCollarStep (-1)).path (physicalLeftInput 1) 4).1.1=(-1:ℂ) := by
      simp [CollarStep.path,physicalLeftInput]
    rw [h,add_neg_cancel,zero_div,norm_zero,zero_pow (by norm_num : 2≠0)]

#print axioms original_actual_left_readout_respects_roundtrip
#print axioms original_actual_reflector_phase_changes_detected_probability
end SAQG.Quantum.Section02
