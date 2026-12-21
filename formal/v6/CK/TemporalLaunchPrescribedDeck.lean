import CK.TemporalLaunchActualDeck
import Mathlib.Analysis.Calculus.Deriv.Shift
/-! The actual prescribed launch rows have the original angular period;
only the freely supplied completion scalar has to return as chosen. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialGramConnection
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 550000

theorem original_temporal_launch_coordinates_carry_angular_deck (q : TemporalLaunchLateral×ℝ) :
    temporalLaunchCoordinates (ParameterCircle.deck q)=nextCauchyAngularDeck (temporalLaunchCoordinates q) := rfl

private theorem actual_source_t_launch_periodic (n : ℕ) (ε α x y : ℝ) :
    sourceTLaunch n ε α x (y+2*Real.pi)=sourceTLaunch n ε α x y := by
  have P:=original_source_launch_and_drive_are_periodic n 0 ε α x 0 0 0
  exact P.2.1 y

theorem original_temporal_launch_prescribed_returns
    (n : ℕ) (α : ℝ) (c : JointTransverse→ℝ) (q : JointTransverse)
    (H : c (nextCauchyAngularDeck q)=c q) :
    actualTemporalLaunchPrescribed n α c (nextCauchyAngularDeck q)=actualTemporalLaunchPrescribed n α c q := by
  have L := actual_source_t_launch_periodic n q.2.2.1 α q.1.1
  have E : (fun y=>sourceTLaunch n q.2.2.1 α q.1.1 (y+2*Real.pi))=
      sourceTLaunch n q.2.2.1 α q.1.1 := funext L
  have Q := deriv_comp_add_const (sourceTLaunch n q.2.2.1 α q.1.1) (2*Real.pi) q.1.2.2
  rw [E] at Q
  change c ((q.1.1,q.1.2.1,q.1.2.2+2*Real.pi),q.2)=c q at H
  unfold actualTemporalLaunchPrescribed nextCauchyAngularDeck originalTemporalLaunchTarget
  simp only
  rw [H,L,Q]

#print axioms original_temporal_launch_coordinates_carry_angular_deck
#print axioms original_temporal_launch_prescribed_returns
end
end SAQG.Sections.Gravity.MaterialExterior
