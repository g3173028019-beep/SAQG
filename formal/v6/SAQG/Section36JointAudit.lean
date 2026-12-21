import SAQG.Section36CommonState
import SAQG.Section36Focusing
import SAQG.Section36MeasuredEcho
import SAQG.Section36Limits
import SAQG.Section36Overlap
import Causal.Section10GeometricCharge

/-! §36 joint same-charge interface (9370–9413), with the exact spectral
pulse on the measured refined clock and no independent fitted Newton
constant. The original proof uses the height family, not arbitrary cuts. -/
noncomputable section
open Set
namespace SAQG.Sections.Conclusion
open SAQG.Quantum SAQG.Sections.Gravity SAQG.Full.Dynamics
open SAQG.Causal SAQG.Causal.Section12
set_option autoImplicit false

variable {H T ι : Type} [DecidableEq H] [Fintype ι]

theorem original_guide_pair_and_gravitational_echo_same_charge
    (Q : Mesh (K:=ℝ) (H:=H) (T:=T))
    (S : SpectralPort ι) (M x a b δ r₁ r₂ : ℝ) (X : 0≤x) (Aa : 0≤a) (Bb : 0≤b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2)
    (A : Q.registeredArea Q.reference=apertureArea r₁ r₂)
    (E : apertureSectorResidual Q S M x a b r₁ r₂=0)
    (F₀ : 0<conclusionGuideCoupling S M x a b)
    (g e z l r V : ℝ) (g₀ : 0<g) (e₀ : 0<e) (z₀ : 0≤z)
    (l₀ : 0<l) (LR : l<r) (V₀ : 0<V) :
    let F := conclusionGuideCoupling S M x a b
    let C := 16*Real.sqrt g*V/(9*Q.calibratedGain)
    HasDerivWithinAt (pairKernelZ S.dynamics M x a b) F (Ioi 0) 0 ∧
    Q.calibratedGain=2*F ∧
    ∃ m∈Ioo l r,
      let t := refinedInterval C g e z l m
      0<t ∧ t=refinedInterval C g e z m r ∧ refinedInterval C g e z l r=2*t ∧
      ∀ ħ I (_ : ħ≠0) (ψ : Wave),
        physicalPulse ħ I (refinedInterval C g e z l r)
          (physicalPulse ħ (-2*I) t (physicalPulse ħ I 0 ψ))=chi ħ (-I^2*t)•ψ := by
  intro F C
  have gain := original_finite_registered_gain_is_same_F Q S M x a b r₁ r₂ A E
  refine ⟨pair_calibration S.dynamics M x a b δ X Aa Bb D (S.dynamics_gap δ G),gain,?_⟩
  let B := 16*Real.sqrt g*V/9
  have B₀ : 0<B := by unfold B; positivity
  obtain ⟨m,hm,Proof⟩ := original_geometry_places_same_charge_echo g₀ e₀ z₀ l₀ LR B₀
  have CE : C=B/(2*F) := by
    unfold C B F
    rw [gain]
    ring
  rw [CE]
  exact ⟨m,hm,Proof F F₀⟩

#print axioms original_guide_pair_and_gravitational_echo_same_charge
#print axioms original_radial_boost_lever
#print axioms original_hinge_charge_residual
#print axioms original_aperture_error_tends_to_same_coupling
#print axioms original_conclusion_same_state_pair_hinges_action
#print axioms original_same_occupied_guide_hinge_focusing
#print axioms original_unique_geometric_clock_midcut
#print axioms original_geometry_places_same_charge_echo
#print axioms original_same_tidal_profile_formation_falls_and_elastic_fails
#print axioms original_conclusion_crossed_strength_at_finite_cutoff
#print axioms SAQG.Release.MetricContinuum.central_optical_exact_pos
#print axioms SAQG.Release.MetricContinuum.first_window_metric_cut_negative
#print axioms SAQG.Causal.Section10.original_product_collar_measures_charge
#print axioms original_overlap_meeting_radial_phase
#print axioms original_overlap_meeting_norm
#print axioms original_overlap_meeting_composes
#print axioms original_overlap_meeting_every_state_reversible
#print axioms original_overlap_meeting_preserves_actual_energy_graph
#print axioms original_overlap_bare_energy_is_actual_square
end SAQG.Sections.Conclusion
