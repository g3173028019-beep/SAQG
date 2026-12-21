import Dynamics.DressedCovariantGammaThreshold
import Dynamics.DressedCovariantSharedGamma
import Dynamics.DressedCovariantHeldIntegral
import Dynamics.DressedCovariantFrozenAverage
import Dynamics.DressedCovariantPhysicalPole
import Dynamics.DressedCovariantMomentum
#print axioms SAQG.Full.Dynamics.actual_covariant_held_generator_entry
#print axioms SAQG.Full.Dynamics.actual_covariant_held_generator_integral_in_positive_frame
#print axioms SAQG.Full.Dynamics.actual_covariant_held_generator_positive_semidefinite
#print axioms SAQG.Full.Dynamics.actual_covariant_mount_operator_solves_diagonal_sylvester
#print axioms SAQG.Full.Dynamics.actual_covariant_mount_operator_entry_adjoint
#print axioms SAQG.Full.Dynamics.actual_covariant_mount_operator_vacuum_no_higher
#print axioms SAQG.Full.Dynamics.actual_covariant_mount_at_equilibrium_matches_original
#print axioms SAQG.Full.Dynamics.actual_covariant_chiral_lower_left_transfer
#print axioms SAQG.Full.Dynamics.actual_covariant_scalar_rotation_preserves_canonical_pairing
#print axioms SAQG.Full.Dynamics.actual_covariant_held_dirac_generator_vacuum_charge_zero
#print axioms SAQG.Full.Dynamics.actual_covariant_held_scalar_generator_vacuum_charge_zero
#print axioms SAQG.Full.Dynamics.actual_covariant_dirac_generator_on_true_product_vacuum
#print axioms SAQG.Full.Dynamics.actual_covariant_scalar_generator_on_true_product_vacuum
#print axioms SAQG.Full.Dynamics.actual_covariant_shared_generator_on_true_product_vacuum
#print axioms SAQG.Full.Dynamics.actual_covariant_dirac_gamma_is_tensor_entry
#print axioms SAQG.Full.Dynamics.actual_covariant_scalar_gamma_is_tensor_entry
#print axioms SAQG.Full.Dynamics.actual_covariant_frozen_coefficient_gap_gamma
#print axioms SAQG.Full.Dynamics.actual_covariant_live_coefficient_gap_gamma
#print axioms SAQG.Full.Dynamics.actual_covariant_frozen_read_is_actual_mount_vacuum_average
#print axioms SAQG.Full.Dynamics.actual_covariant_graph_response_comparison
#print axioms SAQG.Full.Dynamics.actual_covariant_graph_static_and_inertia_loss
#print axioms SAQG.Full.Dynamics.actual_covariant_graph_spacelike_two_sides
#print axioms SAQG.Full.Dynamics.actual_covariant_conjugation_point_spectrum
#print axioms SAQG.Full.Dynamics.finite_covariant_isolated_line_survives_contact
#print axioms SAQG.Full.Dynamics.actual_covariant_held_scalar_mass_square_rotation
#print axioms SAQG.Full.Dynamics.actual_covariant_mount_momentum_for_generator
#print axioms SAQG.Full.Dynamics.actual_covariant_positive_isolated_line_survives_contact

/-! Explicit equilibrium identification with the original signed transfer.
The intertwining used here is an exact property of V, not of independent Y. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix.Norms.L2Operator

theorem actual_covariant_equilibrium_is_original_signed_vertex
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι) (x a b : ℝ) :
    let V := actualDressedOctetPort S x a b
    let Q := actualDressedOctetSign S x a b
    let B := (actualDressedOctetMagnitude S x a b).map Complex.ofRealHom
    let A := (actualCovariantMountGenerator S x a b V).map Complex.ofRealHom
    HasDerivAt (signedVertexMass (Complex.I • A) B)
      (Complex.I • (Q*(V*(G0:Matrix Copy Copy ℝ)*Vᵀ)).map Complex.ofRealHom) 0 := by
  intro V Q B A
  have hQV : Q*V=V*(G0:Matrix Copy Copy ℝ) :=
    actual_octet_dressed_port_intertwines S x a b
  have hJ : (G0:Matrix Copy Copy ℝ)*G0=1 := by
    simpa only [pow_two] using (G0_sq (K:=ℝ))
  have h : Q*(V*(G0:Matrix Copy Copy ℝ)*Vᵀ)=V*Vᵀ := by
    rw [← Matrix.mul_assoc Q (V*G0) Vᵀ,← Matrix.mul_assoc Q V G0,hQV,
      Matrix.mul_assoc V G0 G0,hJ,Matrix.mul_one]
  rw [h]
  exact actual_covariant_mount_at_equilibrium_matches_original S x a b

#print axioms actual_covariant_equilibrium_is_original_signed_vertex

end SAQG.Full.Dynamics
