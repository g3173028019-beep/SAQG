import Quantum.AnalyticBridge
import Dynamics.GuideSectionSixSuppression
import Dynamics.GuideSectionSixEuler
import Dynamics.GuideMixedEndpoints

/-! One physical object throughout §6: the spectral port comes from the same
prepared positive first-order matrix used in the loaded determinant, rather
than a fitted support. -/
noncomputable section
open MeasureTheory Set
namespace SAQG.Quantum
open SAQG.Full.Dynamics
set_option maxHeartbeats 1000000

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {G Guide Record : Type u}

/-- Endpoint differentiation of the exact occupied log-ratio on the prepared
body's own port, and the distinct zero-frequency Euler response. -/
theorem PreparedMass.measured_endpoint_and_euler
    (P : PreparedMass ι G Guide Record) (δ : ℝ) (hδ : 0<δ)
    (hgap : ∀ i, δ≤P.port.mass i^2) (x a b : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) :
    let d := P.port.dynamics
    let hd := P.port.dynamics_gap δ hgap
    8*Real.pi*deriv (fun u => deriv (fun v => P.port.guideJ x u v) b) a =
      measuredAbsoluteGuide d δ hδ hd (x+a+b) ∧
    HasDerivAt (fun c : ℝ => Real.log (1+c*P.port.T 0))
      ((guideF d 0+(x+a+b))⁻¹) (x+a+b) := by
  intro d hd
  constructor
  · have hh := actual_guide_mixed_station_exact d x a b δ hx ha hb hδ hd
    simpa only [d, P.port.dynamics_work, measuredAbsoluteGuide, inverseGuideMoment,
      pow_one, add_comm (x+a+b)] using hh
  · have he := guide_edge_positive d δ hδ hd
    have hh := measuredGuide_static_euler_deriv d δ hδ hd (x+a+b) (by linarith)
    simpa only [d, P.port.dynamics_T] using hh

#print axioms PreparedMass.measured_endpoint_and_euler
end SAQG.Quantum
