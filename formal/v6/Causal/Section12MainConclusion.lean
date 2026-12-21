import Causal.Section12CompactMetric
import Causal.Section12EqualCuts
import Causal.Section12Readout
import Causal.Section12ClosedGraph
import Causal.ActualAbelStrong
import Causal.ActualAllHeightAngleContractions
import Causal.ActualAllHeightCellVolume
import Causal.ActualAllHeightInterior
import Causal.ActualAllHeightPerturbedCuts
import Causal.ActualAllHeightPhaseExchange
import Causal.ActualAllHeightPoleRates
import Causal.ActualAllHeightPoleRows
import Causal.ActualAllHeightReducedQuadratic
import Causal.ActualAllHeightRefinement
import Causal.ActualAllHeightSourceIntervals
import Causal.ActualAllHeightSpacelikeRays
import Causal.ActualAllLengthSchlafli
import Causal.ActualChronologicalRegistration
import Causal.ActualCutConstraintPhases
import Causal.ActualFlatClosedStarAngles
import Causal.ActualFlatClosedStarJets
import Causal.ActualFlatCutWardTangent
import Causal.ActualHeightAlgebraicMeshError
import Causal.ActualHeightCubicExpansion
import Causal.ActualHeightMeshNorm
import Causal.ActualHeightRegistration
import Causal.ActualLateralCellVolume
import Causal.ActualMiddleActionWard
import Causal.ActualMiddleBoundaryWard
import Causal.ActualMiddleTurnCancellation
import Causal.ActualNearbyDefect
import Causal.ActualOpenPoleSchlafli
import Causal.ActualRegisteredSchlafli
import Causal.ActualSpectralCutGenerator
import Causal.ActualStationarySchur
import Causal.ActualStrictLengthNeighborhood
import Causal.ActualSubdivisionDefect
import Causal.ActualSubdivisionExcess
import Causal.ActualSwappedRawMixed
import Causal.ActualTenSlotWardGluing
import Causal.ActualWardConstraintDomains
import Causal.ActualWardInheritedCutPhase
import Causal.ActualWardPhysicalAction
import Causal.AngularRows
import Causal.BipyramidChronology
import Causal.ClosedInteriorAction
import Causal.CutConstraintCore
import Causal.CutConstraintIntertwining
import Causal.CutConstraintQuotient
import Causal.DirectChronologicalRaw
import Causal.FiniteStep
import Causal.Fresnel
import Causal.FullWedge
import Causal.MovingCut
import Causal.NormalAngle
import Causal.NorthReferenceBranch
import Causal.Refinement
import Causal.RegisteredCellSchlafli
import Causal.RegisteredExterior
import Causal.Response
import Causal.Section12BrokenEndpoint
import Causal.Section12CapTurning
import Causal.Section12ClockBoundary
import Causal.Section12CoherentCode
import Causal.Section12CoherentReturn
import Causal.Section12EndpointObservable
import Causal.Section12ExteriorOpen
import Causal.Section12ExteriorUniform
import Causal.Section12FourierPulse
import Causal.Section12GaussianPacket
import Causal.Section12Heisenberg
import Causal.Section12IndependentPhases
import Causal.Section12InheritedQuadratic
import Causal.Section12LateralRate
import Causal.Section12LateralSchur
import Causal.Section12MatchedCap
import Causal.Section12MeasuredMatrices
import Causal.Section12MeasuredObstruction
import Causal.Section12MeasuredPhaseRegular
import Causal.Section12MinimaxPacket
import Causal.Section12MomentumEcho
import Causal.Section12NativeControls
import Causal.Section12NativeDomain
import Causal.Section12NativeDyadAction
import Causal.Section12NativeEquatorialSum
import Causal.Section12NativeFiniteTilt
import Causal.Section12NativeFlatDefects
import Causal.Section12NativeFrameSigns
import Causal.Section12NativeJunction
import Causal.Section12NativeOffAxisHessian
import Causal.Section12NativePolarSum
import Causal.Section12NativeRefinedLine
import Causal.Section12NativeShiftedGram
import Causal.Section12NativeSummedAction
import Causal.Section12NativeTenWard
import Causal.Section12NativeTiltJets
import Causal.Section12NativeWedgeWeights
import Causal.Section12PerturbedDefectJet
import Causal.Section12PerturbedStars
import Causal.Section12PhysicalAbel
import Causal.Section12PhysicalPhase
import Causal.Section12ProjectedCells
import Causal.Section12RawCapFacts
import Causal.Section12RealObstruction
import Causal.Section12Robertson
import Causal.Section12SecantRefinement
import Causal.Section12ShapeScaling
import Causal.Section12ShortIntegral
import Causal.Section12SingleCutPhase
import Causal.Section12SlopeWardCap
import Causal.Section12StationaryPhysical
import Causal.Section12ThinStroke
import Causal.Section12TiltWardCoordinates
import Causal.Section12TiltedActionRows
import Causal.Section12TiltedAngular
import Causal.Section12TiltedAreaForce
import Causal.Section12TiltedBoundaryJet
import Causal.Section12TiltedGaugeSplit
import Causal.Section12TiltedGoodStep
import Causal.Section12TiltedLengthJet
import Causal.Section12TransportDomain
import Causal.Section12TrueTiltedAction
import Causal.Section12TruncatedFresnel
import Causal.Section12UniformFlat
import Causal.Section12UniformInterior
import Causal.Section12UniformMeasuredHessian
import Causal.SourceHeightAlgebraicMeshBound
import Causal.SourceHeightCubicExpansion
import Causal.SourceHeightDividedDefect
import Causal.SourceReferenceCoefficient
import Causal.Transfer
import Causal.UniformActualCutMargins
import Causal.Unitary

/-! End-to-end test: the two admissible physical refinements yield different
endpoint commutators and the balanced source returns the same mode. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12 Filter
open scoped Topology
noncomputable section
theorem native_slicing_obstruction_and_return (c h : ℝ) (hc : 0<c) (H : h≠0) (a : RegisteredOpenHinge→ℝ) :
    (∀ᶠ b : ℝ in 𝓝 0,b≠0→∃ η : ℝ,0<η ∧ ∀ δ : ℝ,0<δ→δ<η→
      ∀ f : Test,f≠0→endpointBracket h (physicalLineInt c 0 0 2 (2+δ)+physicalLineInt c 0 0 (2+δ) (2+2*δ)) f≠
        endpointBracket h (physicalLineInt c (-2*b) b 2 (2+δ)+physicalLineInt c ((2+2*δ)*b) (-b) (2+δ) (2+2*δ)) f) ∧
    (∀ r t : ℝ,∀ f : Wave,nativeQPulse h r (2*t) (nativeQPulse h (-2*r) t (nativeQPulse h r 0 f))=chi h (-r^2*t)•f) :=
  ⟨physical_broken_endpoint_bracket c h hc H a,fun r t f=>actual_return_on_all_Q_waves h r t H f⟩
end
end SAQG.Causal.FacetTransport

#print axioms SAQG.Causal.FacetTransport.native_slicing_obstruction_and_return
#print axioms SAQG.Causal.DevelopedWedge.action_stationary
#print axioms SAQG.Causal.DevelopedWedge.finite_action_to_kernel
#print axioms SAQG.Causal.DevelopedWedge.nonzero_boundary_witness
#print axioms SAQG.Causal.DevelopedWedge.tent_schur_action
#print axioms SAQG.Causal.FacetTransport.ActualFlatClosedStep.actual_anchored_pole_hessian_flat_zero
#print axioms SAQG.Causal.FacetTransport.ActualFlatClosedStep.actual_anchored_probe_row_along_frozen
#print axioms SAQG.Causal.FacetTransport.ActualFlatClosedStep.closed_turn_ambient_to_frozen_jet
#print axioms SAQG.Causal.FacetTransport.ActualFlatClosedStep.cone_projection_of_actual_flat_sq
#print axioms SAQG.Causal.FacetTransport.ActualFlatClosedStep.equatorial_closed_angles_near
#print axioms SAQG.Causal.FacetTransport.ActualFlatClosedStep.frozen_all_five_closed_defect_jets_zero
#print axioms SAQG.Causal.FacetTransport.ActualFlatClosedStep.polar_closed_angles_near
#print axioms SAQG.Causal.FacetTransport.MiddleTurnPath.strict_initial
#print axioms SAQG.Causal.FacetTransport.TiltStep.actual_anchored_pole_hessian_flat_zero
#print axioms SAQG.Causal.FacetTransport.TiltStep.actual_anchored_probe_row_along_frozen
#print axioms SAQG.Causal.FacetTransport.TiltStep.boundary_jet
#print axioms SAQG.Causal.FacetTransport.TiltStep.closed_probe_row_zero_jet
#print axioms SAQG.Causal.FacetTransport.TiltStep.closed_turn_ambient_to_frozen_jet
#print axioms SAQG.Causal.FacetTransport.TiltStep.cone_projection_of_actual_flat_sq
#print axioms SAQG.Causal.FacetTransport.TiltStep.equatorial_closed_angles_near
#print axioms SAQG.Causal.FacetTransport.TiltStep.frozen_all_five_closed_defect_jets_zero
#print axioms SAQG.Causal.FacetTransport.TiltStep.frozen_jet
#print axioms SAQG.Causal.FacetTransport.TiltStep.point_zero
#print axioms SAQG.Causal.FacetTransport.TiltStep.polar_closed_angles_near
#print axioms SAQG.Causal.FacetTransport.TiltStep.sq_zero
#print axioms SAQG.Causal.FacetTransport.TiltStep.variation_reads
#print axioms SAQG.Causal.FacetTransport.actual_abel_fourier_step_strong
#print axioms SAQG.Causal.FacetTransport.actual_all_closed_stars_common_open
#print axioms SAQG.Causal.FacetTransport.actual_all_height_cell_det_negative
#print axioms SAQG.Causal.FacetTransport.actual_all_height_closed_area_scales
#print axioms SAQG.Causal.FacetTransport.actual_all_height_closed_defects_zero
#print axioms SAQG.Causal.FacetTransport.actual_all_height_defect_slope
#print axioms SAQG.Causal.FacetTransport.actual_all_height_exterior_both_ray_norms_positive
#print axioms SAQG.Causal.FacetTransport.actual_all_height_exterior_branch
#print axioms SAQG.Causal.FacetTransport.actual_all_height_length_read
#print axioms SAQG.Causal.FacetTransport.actual_all_height_pole_stationary
#print axioms SAQG.Causal.FacetTransport.actual_all_height_projected_pole
#print axioms SAQG.Causal.FacetTransport.actual_all_height_reduced_refinement_strong
#print axioms SAQG.Causal.FacetTransport.actual_all_height_width_scaled_pole_gram_rate
#print axioms SAQG.Causal.FacetTransport.actual_all_height_width_scaled_star_rate
#print axioms SAQG.Causal.FacetTransport.actual_all_length_cell_schlafli
#print axioms SAQG.Causal.FacetTransport.actual_all_length_schlafli_regroup
#print axioms SAQG.Causal.FacetTransport.actual_all_middle_registered_turns_cancel_on_one_neighborhood
#print axioms SAQG.Causal.FacetTransport.actual_anchored_pole_equation_neighborhood
#print axioms SAQG.Causal.FacetTransport.actual_anchored_reference_pole_hessian
#print axioms SAQG.Causal.FacetTransport.actual_anchored_reference_pole_stationary
#print axioms SAQG.Causal.FacetTransport.actual_arbitrarily_fine_uniform_cut_facets
#print axioms SAQG.Causal.FacetTransport.actual_branches_common_open_at
#print axioms SAQG.Causal.FacetTransport.actual_cell_has_ten_registered_hinges
#print axioms SAQG.Causal.FacetTransport.actual_cell_schlafli_of_registered_conormals
#print axioms SAQG.Causal.FacetTransport.actual_chronological_exterior_branch
#print axioms SAQG.Causal.FacetTransport.actual_chronological_pole_stationary
#print axioms SAQG.Causal.FacetTransport.actual_chronological_subdivision_defect
#print axioms SAQG.Causal.FacetTransport.actual_closed_action_smooth
#print axioms SAQG.Causal.FacetTransport.actual_closed_all_height_bracket_coeff_table
#print axioms SAQG.Causal.FacetTransport.actual_common_clock_crosses_caps
#print axioms SAQG.Causal.FacetTransport.actual_constraint_phases_agree_on_registered_physical_section
#print axioms SAQG.Causal.FacetTransport.actual_control_aggregate
#print axioms SAQG.Causal.FacetTransport.actual_cut_constraint_end_diagonal_is_measured
#print axioms SAQG.Causal.FacetTransport.actual_density_at_origin
#print axioms SAQG.Causal.FacetTransport.actual_endpoint_difference
#print axioms SAQG.Causal.FacetTransport.actual_ext_scaled_first
#print axioms SAQG.Causal.FacetTransport.actual_finite_height_step_volume
#print axioms SAQG.Causal.FacetTransport.actual_first_equator_relation
#print axioms SAQG.Causal.FacetTransport.actual_first_pole_relation
#print axioms SAQG.Causal.FacetTransport.actual_flat_pole_row_at_strict_lengths
#print axioms SAQG.Causal.FacetTransport.actual_flat_ward_every_tip_covector
#print axioms SAQG.Causal.FacetTransport.actual_flat_ward_leg_jet
#print axioms SAQG.Causal.FacetTransport.actual_flat_ward_three_independent_tips
#print axioms SAQG.Causal.FacetTransport.actual_four_dyad_brackets
#print axioms SAQG.Causal.FacetTransport.actual_free_intervals_distinguish_l2_waves
#print axioms SAQG.Causal.FacetTransport.actual_height_apex_velocity_cast
#print axioms SAQG.Causal.FacetTransport.actual_height_cell_congruence
#print axioms SAQG.Causal.FacetTransport.actual_height_cell_det_scales
#print axioms SAQG.Causal.FacetTransport.actual_height_hessian_reads_directional
#print axioms SAQG.Causal.FacetTransport.actual_height_quadratic_pole_stationary_iff
#print axioms SAQG.Causal.FacetTransport.actual_height_quadratic_reads_rows
#print axioms SAQG.Causal.FacetTransport.actual_height_reduced_quadratic_phase_split
#print axioms SAQG.Causal.FacetTransport.actual_height_refinement_algebraic_mesh_squared
#print axioms SAQG.Causal.FacetTransport.actual_height_refinement_norm_mesh_squared
#print axioms SAQG.Causal.FacetTransport.actual_height_registration_continuous
#print axioms SAQG.Causal.FacetTransport.actual_height_registration_reads_concrete
#print axioms SAQG.Causal.FacetTransport.actual_height_weighted_angle_slope
#print axioms SAQG.Causal.FacetTransport.actual_inherited_anchor_phases_cancel
#print axioms SAQG.Causal.FacetTransport.actual_inherited_dressed_kernel_intertwines_incoming_gauge_test
#print axioms SAQG.Causal.FacetTransport.actual_inherited_dressed_kernel_satisfies_outgoing_constraints
#print axioms SAQG.Causal.FacetTransport.actual_inherited_phase_fiber_smooth
#print axioms SAQG.Causal.FacetTransport.actual_inherited_quadratic_action_source_split
#print axioms SAQG.Causal.FacetTransport.actual_inherited_refined_cut_preserves_constraints_and_norm
#print axioms SAQG.Causal.FacetTransport.actual_inserted_cut_is_literal_common
#print axioms SAQG.Causal.FacetTransport.actual_inserted_height_leg_table
#print axioms SAQG.Causal.FacetTransport.actual_lateral_cell_gram_congruence
#print axioms SAQG.Causal.FacetTransport.actual_lateral_cell_volume_scales
#print axioms SAQG.Causal.FacetTransport.actual_lateral_length_read
#print axioms SAQG.Causal.FacetTransport.actual_leg_components
#print axioms SAQG.Causal.FacetTransport.actual_measured_short_step_cubic_coefficient_and_quartic
#print axioms SAQG.Causal.FacetTransport.actual_measured_step_four_tip_domain
#print axioms SAQG.Causal.FacetTransport.actual_middle_all_area_force_first_derivative
#print axioms SAQG.Causal.FacetTransport.actual_middle_glued_hessian_is_stationary
#print axioms SAQG.Causal.FacetTransport.actual_middle_matched_area_force_first_derivative
#print axioms SAQG.Causal.FacetTransport.actual_middle_registered_turns_cancel_matched_anchors
#print axioms SAQG.Causal.FacetTransport.actual_native_junction
#print axioms SAQG.Causal.FacetTransport.actual_native_line_mesh
#print axioms SAQG.Causal.FacetTransport.actual_open_constant_anchor_zero_pole_response
#print axioms SAQG.Causal.FacetTransport.actual_outer_exit_representatives_differ_by_tip
#print axioms SAQG.Causal.FacetTransport.actual_path_interval_total_reads_source
#print axioms SAQG.Causal.FacetTransport.actual_polar_hat_sum
#print axioms SAQG.Causal.FacetTransport.actual_positive_height_paths_with_vanishing_mesh
#print axioms SAQG.Causal.FacetTransport.actual_real_height_alternating_same_full_legs
#print axioms SAQG.Causal.FacetTransport.actual_real_height_alternating_same_perturbed_cut
#print axioms SAQG.Causal.FacetTransport.actual_real_height_interval_from_measured_rows
#print axioms SAQG.Causal.FacetTransport.actual_real_height_perturbations_read_physical_q
#print axioms SAQG.Causal.FacetTransport.actual_ref_abel_dressed_strong
#print axioms SAQG.Causal.FacetTransport.actual_reference_stationary_schur_negative
#print axioms SAQG.Causal.FacetTransport.actual_reference_uses_source_Q_coordinates
#print axioms SAQG.Causal.FacetTransport.actual_reference_volume_every_cell
#print axioms SAQG.Causal.FacetTransport.actual_refined_cut_has_time_generator
#print axioms SAQG.Causal.FacetTransport.actual_refined_cut_schrodinger_equation
#print axioms SAQG.Causal.FacetTransport.actual_registered_action_all_length_area_row
#print axioms SAQG.Causal.FacetTransport.actual_registered_schlafli_neighborhood
#print axioms SAQG.Causal.FacetTransport.actual_second_polar_equator_relation
#print axioms SAQG.Causal.FacetTransport.actual_small_bent_routes
#print axioms SAQG.Causal.FacetTransport.actual_stationary_all_thin_positive_height_intervals
#print axioms SAQG.Causal.FacetTransport.actual_stationary_pole_section
#print axioms SAQG.Causal.FacetTransport.actual_stationary_reduced_uv_mixed
#print axioms SAQG.Causal.FacetTransport.actual_strict_length_branches_open_at
#print axioms SAQG.Causal.FacetTransport.actual_subdivision_distinguishes_aligned_l2_transfers
#print axioms SAQG.Causal.FacetTransport.actual_subdivision_distinguishes_aligned_mod_scalar
#print axioms SAQG.Causal.FacetTransport.actual_sum_height_angle_numer
#print axioms SAQG.Causal.FacetTransport.actual_thin_facet_coordinates_nondegenerate
#print axioms SAQG.Causal.FacetTransport.actual_three_dyad_brackets
#print axioms SAQG.Causal.FacetTransport.actual_triple_gram_affine_rebase
#print axioms SAQG.Causal.FacetTransport.actual_two_slope_ward_caps
#print axioms SAQG.Causal.FacetTransport.actual_uniform_cap_spacelike
#print axioms SAQG.Causal.FacetTransport.actual_uniform_internal_plane_spacelike
#print axioms SAQG.Causal.FacetTransport.actual_ward_QQ_is_source_mixed
#print axioms SAQG.Causal.FacetTransport.actual_ward_arbitrary_anchor_mixed_block
#print axioms SAQG.Causal.FacetTransport.actual_ward_matched_endpoint_phases_cancel
#print axioms SAQG.Causal.FacetTransport.actual_ward_mixed_block_physical_only
#print axioms SAQG.Causal.FacetTransport.actual_ward_step_middle_stationary
#print axioms SAQG.Causal.FacetTransport.actual_ward_step_source_endpoint_split
#print axioms SAQG.Causal.FacetTransport.actual_weighted_equatorial_wedge
#print axioms SAQG.Causal.FacetTransport.actual_weighted_five_star_sum
#print axioms SAQG.Causal.FacetTransport.actual_weighted_polar_wedge
#print axioms SAQG.Causal.FacetTransport.actual_weighted_tilted_wedge
#print axioms SAQG.Causal.FacetTransport.actual_zero_width_lengths
#print axioms SAQG.Causal.FacetTransport.ambient_turn_scale
#print axioms SAQG.Causal.FacetTransport.anySignedGramJet
#print axioms SAQG.Causal.FacetTransport.buildActualRegisteredCellWitness
#print axioms SAQG.Causal.FacetTransport.cap_glue_general
#print axioms SAQG.Causal.FacetTransport.cap_registered_native
#print axioms SAQG.Causal.FacetTransport.cap_strict_open
#print axioms SAQG.Causal.FacetTransport.cellGap_eq
#print axioms SAQG.Causal.FacetTransport.cellGap_polar
#print axioms SAQG.Causal.FacetTransport.closed_wedge_area_volume
#print axioms SAQG.Causal.FacetTransport.common_native_branches
#print axioms SAQG.Causal.FacetTransport.defect_independent_of_width
#print axioms SAQG.Causal.FacetTransport.eleven_independent_gram_jets
#print axioms SAQG.Causal.FacetTransport.eq_wedge_from_native_dyad
#print axioms SAQG.Causal.FacetTransport.exact_actual_all_height_pole_rows
#print axioms SAQG.Causal.FacetTransport.exact_actual_direct_raw_mixed_zero
#print axioms SAQG.Causal.FacetTransport.exact_actual_height_schur_to_source
#print axioms SAQG.Causal.FacetTransport.exact_actual_quad
#print axioms SAQG.Causal.FacetTransport.exact_actual_reduced_source_mixed
#print axioms SAQG.Causal.FacetTransport.exact_actual_swapped_raw_mixed_zero
#print axioms SAQG.Causal.FacetTransport.exact_chronological_closed_defects_zero
#print axioms SAQG.Causal.FacetTransport.exact_source_reference_coefficient
#print axioms SAQG.Causal.FacetTransport.ext_actual_ray₀
#print axioms SAQG.Causal.FacetTransport.exterior_regularized_margins
#print axioms SAQG.Causal.FacetTransport.finite_flat_action_pole_row
#print axioms SAQG.Causal.FacetTransport.finite_flat_defects_near
#print axioms SAQG.Causal.FacetTransport.finite_flat_gram_table
#print axioms SAQG.Causal.FacetTransport.finite_flat_points
#print axioms SAQG.Causal.FacetTransport.finite_native_schur_near
#print axioms SAQG.Causal.FacetTransport.forward_step_table
#print axioms SAQG.Causal.FacetTransport.four_actual_leg_density_smooth
#print axioms SAQG.Causal.FacetTransport.genuine_reduced_mixed
#print axioms SAQG.Causal.FacetTransport.genuine_stationary_solution
#print axioms SAQG.Causal.FacetTransport.latExt_norm
#print axioms SAQG.Causal.FacetTransport.latExt_tangent
#print axioms SAQG.Causal.FacetTransport.latTip_realizes
#print axioms SAQG.Causal.FacetTransport.lateral_radial_ident
#print axioms SAQG.Causal.FacetTransport.left_native_cap_read
#print axioms SAQG.Causal.FacetTransport.left_pad_is_same
#print axioms SAQG.Causal.FacetTransport.lineA_near_origin_pos
#print axioms SAQG.Causal.FacetTransport.lineLength_axis_positive
#print axioms SAQG.Causal.FacetTransport.lineLength_continuous
#print axioms SAQG.Causal.FacetTransport.matching_cap_area_force
#print axioms SAQG.Causal.FacetTransport.matching_cap_weight
#print axioms SAQG.Causal.FacetTransport.matching_frozen_legs
#print axioms SAQG.Causal.FacetTransport.measured_cut_dress_derivative
#print axioms SAQG.Causal.FacetTransport.measured_integrated_path_obstruction
#print axioms SAQG.Causal.FacetTransport.measured_lateral_pos_near
#print axioms SAQG.Causal.FacetTransport.measured_matrix_read
#print axioms SAQG.Causal.FacetTransport.native_actual_column_aggregates
#print axioms SAQG.Causal.FacetTransport.native_all_slope_caps
#print axioms SAQG.Causal.FacetTransport.native_angular_dyad
#print axioms SAQG.Causal.FacetTransport.native_closed_branch_uniform_width
#print axioms SAQG.Causal.FacetTransport.native_exterior_uniform_near_collapse
#print axioms SAQG.Causal.FacetTransport.native_flat_uniform_width
#print axioms SAQG.Causal.FacetTransport.native_gram_col
#print axioms SAQG.Causal.FacetTransport.native_interior_width_transport
#print axioms SAQG.Causal.FacetTransport.native_orient_uniform
#print axioms SAQG.Causal.FacetTransport.native_pole_negative
#print axioms SAQG.Causal.FacetTransport.native_pole_slope_from_columns
#print axioms SAQG.Causal.FacetTransport.native_reference_cap
#print axioms SAQG.Causal.FacetTransport.native_schur_uniform_thin
#print axioms SAQG.Causal.FacetTransport.native_shifted_ray_sums
#print axioms SAQG.Causal.FacetTransport.native_star_dyad
#print axioms SAQG.Causal.FacetTransport.native_three_control_jets
#print axioms SAQG.Causal.FacetTransport.native_tilted_branches_open
#print axioms SAQG.Causal.FacetTransport.native_tilted_constant_Q
#print axioms SAQG.Causal.FacetTransport.native_tilted_first_gram
#print axioms SAQG.Causal.FacetTransport.native_tilted_gauge_leg
#print axioms SAQG.Causal.FacetTransport.native_tilted_hessian_rows
#print axioms SAQG.Causal.FacetTransport.native_tilted_pole_square
#print axioms SAQG.Causal.FacetTransport.native_tilted_projected_volume
#print axioms SAQG.Causal.FacetTransport.native_tilted_schur
#print axioms SAQG.Causal.FacetTransport.native_tilted_second_gram
#print axioms SAQG.Causal.FacetTransport.native_two_slopes_ten_ward
#print axioms SAQG.Causal.FacetTransport.num_is_measured_line
#print axioms SAQG.Causal.FacetTransport.perturbed_cap_zero
#print axioms SAQG.Causal.FacetTransport.physical_broken_endpoint_bracket
#print axioms SAQG.Causal.FacetTransport.physical_broken_limit_strict
#print axioms SAQG.Causal.FacetTransport.pole_wedge_from_native_dyad
#print axioms SAQG.Causal.FacetTransport.raw_cap_scale
#print axioms SAQG.Causal.FacetTransport.real_anchored_reference_pole_hessian_of_registered_conormals
#print axioms SAQG.Causal.FacetTransport.reference_cap_strict
#print axioms SAQG.Causal.FacetTransport.reference_cartesian_oblique_same_metric
#print axioms SAQG.Causal.FacetTransport.reference_chart_has_actual_measured_ray
#print axioms SAQG.Causal.FacetTransport.reference_ring_common_open_neighborhood
#print axioms SAQG.Causal.FacetTransport.reference_ring_measured_branch_common_open
#print axioms SAQG.Causal.FacetTransport.registered_open_frame_is_actual
#print axioms SAQG.Causal.FacetTransport.regular_measured_cut_phase
#print axioms SAQG.Causal.FacetTransport.regular_read
#print axioms SAQG.Causal.FacetTransport.regular_tilted_step
#print axioms SAQG.Causal.FacetTransport.right_native_cap_read
#print axioms SAQG.Causal.FacetTransport.right_pad_is_same
#print axioms SAQG.Causal.FacetTransport.scale_first_ambient_frame
#print axioms SAQG.Causal.FacetTransport.secant_continuous_near
#print axioms SAQG.Causal.FacetTransport.secant_diag
#print axioms SAQG.Causal.FacetTransport.separated_endpoint_brackets
#print axioms SAQG.Causal.FacetTransport.signed_turn_scale
#print axioms SAQG.Causal.FacetTransport.single_cut_inherited
#print axioms SAQG.Causal.FacetTransport.source_lateral_phase_split
#print axioms SAQG.Causal.FacetTransport.strict_reference_north_rational
#print axioms SAQG.Causal.FacetTransport.strict_reference_north_real
#print axioms SAQG.Causal.FacetTransport.tOrigin_measurements
#print axioms SAQG.Causal.FacetTransport.tOrigin_uniform_positivity
#print axioms SAQG.Causal.FacetTransport.ten_slot_native_split
#print axioms SAQG.Causal.FacetTransport.tilted_QQ_identified
#print axioms SAQG.Causal.FacetTransport.tilted_flat_tip_lift
#print axioms SAQG.Causal.FacetTransport.tilted_frame_scaled
#print axioms SAQG.Causal.FacetTransport.tilted_measured_action_with_one_G
#print axioms SAQG.Causal.FacetTransport.tilted_variation_end_split
#print axioms SAQG.Causal.FacetTransport.true_tilted_junction
#print axioms SAQG.Causal.FacetTransport.true_two_slope_phases
#print axioms SAQG.Causal.FacetTransport.two_ordered_pairs_per_registered_hinge
#print axioms SAQG.Causal.FacetTransport.uniform_actual_cap_minor_bound
#print axioms SAQG.Causal.FacetTransport.ward_leg_physical_Q
#print axioms SAQG.Causal.Section12.SP_symmetric
#print axioms SAQG.Causal.Section12.SX_symmetric
#print axioms SAQG.Causal.Section12.SY_symmetric
#print axioms SAQG.Causal.Section12.actual_interaction_kick
#print axioms SAQG.Causal.Section12.actual_multiplier_heisenberg
#print axioms SAQG.Causal.Section12.actual_pole_distance
#print axioms SAQG.Causal.Section12.actual_position_pulse
#print axioms SAQG.Causal.Section12.actual_return_on_all_Q_waves
#print axioms SAQG.Causal.Section12.angular_schur_interval
#print axioms SAQG.Causal.Section12.arbitrary_endpoint_max
#print axioms SAQG.Causal.Section12.arbitrary_mesh_secant_integral
#print axioms SAQG.Causal.Section12.best_packet_P
#print axioms SAQG.Causal.Section12.best_packet_endpoints
#print axioms SAQG.Causal.Section12.best_packet_width
#print axioms SAQG.Causal.Section12.binary_output_norm
#print axioms SAQG.Causal.Section12.character_intertwines
#print axioms SAQG.Causal.Section12.clock_diverges_at_zero
#print axioms SAQG.Causal.Section12.clock_zero_lower
#print axioms SAQG.Causal.Section12.coherent_three_cut_code
#print axioms SAQG.Causal.Section12.decode_encode_flags
#print axioms SAQG.Causal.Section12.decoded_coherent_echo
#print axioms SAQG.Causal.Section12.den_zero
#print axioms SAQG.Causal.Section12.dirs_commute
#print axioms SAQG.Causal.Section12.dressed_height_commutes
#print axioms SAQG.Causal.Section12.endpoint_commutator
#print axioms SAQG.Causal.Section12.endpoint_commutator_schwartz
#print axioms SAQG.Causal.Section12.finite_pole_gram
#print axioms SAQG.Causal.Section12.four_angular_brackets
#print axioms SAQG.Causal.Section12.fourier_kick_is_shift
#print axioms SAQG.Causal.Section12.full_height_dress
#print axioms SAQG.Causal.Section12.gram_drop
#print axioms SAQG.Causal.Section12.height_commutes_gauge
#print axioms SAQG.Causal.Section12.heisenberg_core_read
#print axioms SAQG.Causal.Section12.hilbertImpulse_norm
#print axioms SAQG.Causal.Section12.local_gate_on_code
#print axioms SAQG.Causal.Section12.local_star_on_repeated_bit
#print axioms SAQG.Causal.Section12.measured_pulse_echo
#print axioms SAQG.Causal.Section12.measured_truncated_gaussian
#print axioms SAQG.Causal.Section12.midpoint_covariance_zero
#print axioms SAQG.Causal.Section12.minimax_shape_scaling
#print axioms SAQG.Causal.Section12.moving_phase_height_deriv
#print axioms SAQG.Causal.Section12.native_dressed_pde_commutator
#print axioms SAQG.Causal.Section12.packet_L2
#print axioms SAQG.Causal.Section12.packet_density
#print axioms SAQG.Causal.Section12.packet_endpoint_uncertainty
#print axioms SAQG.Causal.Section12.packet_position
#print axioms SAQG.Causal.Section12.packet_position_variance
#print axioms SAQG.Causal.Section12.packet_quadratic_read
#print axioms SAQG.Causal.Section12.packet_two_moments
#print axioms SAQG.Causal.Section12.projected_equatorial_sum
#print axioms SAQG.Causal.Section12.rayDrop_kills
#print axioms SAQG.Causal.Section12.refined_stroke_limit
#print axioms SAQG.Causal.Section12.relative_stroke_shape
#print axioms SAQG.Causal.Section12.return_on_representatives
#print axioms SAQG.Causal.Section12.separable_pure_determinant
#print axioms SAQG.Causal.Section12.shape_refined_time
#print axioms SAQG.Causal.Section12.short_integral_positive
#print axioms SAQG.Causal.Section12.short_integral_quadratic
#print axioms SAQG.Causal.Section12.short_step_half
#print axioms SAQG.Causal.Section12.signed_lateral_pole
#print axioms SAQG.Causal.Section12.star_impulse_kills_displacements
#print axioms SAQG.Causal.Section12.step_count_budget
#print axioms SAQG.Causal.Section12.strict_interior_optimum
#print axioms SAQG.Causal.Section12.three_impulse_hilbert_echo
#print axioms SAQG.Causal.Section12.three_polar_brackets
#print axioms SAQG.Causal.Section12.tilted_three_contractions
#print axioms SAQG.Causal.Section12.transverse_equator_relations
#print axioms SAQG.Causal.Section12.truncated_abel_exact
#print axioms SAQG.Causal.Section12.truncated_damped
#print axioms SAQG.Causal.Section12.twice_projected_relations
#print axioms SAQG.Causal.Section12.two_control_determinant
#print axioms SAQG.Causal.Section12.two_source_character
#print axioms SAQG.Causal.Section12.wedge_rate_exact_symmetric
#print axioms SAQG.Causal.Section12.wedge_rate_slope_curvature
#print axioms SAQG.Causal.Section12.wedge_rate_strict
#print axioms SAQG.Causal.Section12.zero_kick_fourier
#print axioms SAQG.Causal.Section12.zero_kick_inverse_Fourier
#print axioms SAQG.Causal.StepGeometry.angle_row_uU
#print axioms SAQG.Causal.StepGeometry.angle_row_uV
#print axioms SAQG.Causal.StepGeometry.angle_row_uu
#print axioms SAQG.Causal.StepGeometry.fresnel_squared
#print axioms SAQG.Causal.StepGeometry.mixed_neg
#print axioms SAQG.Causal.StepGeometry.raw_stroke_per_momentum
#print axioms SAQG.Causal.StepGeometry.schur_mixed_formula
#print axioms SAQG.Causal.StepGeometry.stationary_pole_closed
#print axioms SAQG.Causal.StepGeometry.tau_closed
#print axioms SAQG.Causal.StepGeometry.unique_stationary_pole
#print axioms SAQG.Causal.TimePartition.exists_fine
#print axioms SAQG.Causal.WedgeDelta.gram_derivative_all
#print axioms SAQG.Causal.WedgeDelta.signed_angle_chain
#print axioms SAQG.Causal.abel_exponent_at_zero
#print axioms SAQG.Causal.actual_bipyramid_crossings_no_cycle
#print axioms SAQG.Causal.actual_shared_plane_crossing_direction
#print axioms SAQG.Causal.actual_source_compact_algebraic_mesh_squared
#print axioms SAQG.Causal.actual_source_height_cubic_coefficient_and_quartic
#print axioms SAQG.Causal.actual_source_single_step_algebraic_cubic
#print axioms SAQG.Causal.area_transfer_phase_formula
#print axioms SAQG.Causal.balanced_experiment_return
#print axioms SAQG.Causal.balanced_source_is_invariant
#print axioms SAQG.Causal.balanced_three_impulses
#print axioms SAQG.Causal.bipyramid_support_plane_table
#print axioms SAQG.Causal.causal_abel_limit
#print axioms SAQG.Causal.charge_from_preparation
#print axioms SAQG.Causal.commuting_source_residual
#print axioms SAQG.Causal.constraint_chart_physical_read
#print axioms SAQG.Causal.constraint_chart_tip_read
#print axioms SAQG.Causal.constraint_divide_out_gauge_volume
#print axioms SAQG.Causal.cut_constraint_step_preserves_joint_kernel_and_norm
#print axioms SAQG.Causal.cut_coord_decomposition
#print axioms SAQG.Causal.cut_insertion_unitary
#print axioms SAQG.Causal.dressed_cut_kernel_incoming_constraint_boundary_term
#print axioms SAQG.Causal.dressed_cut_kernel_intertwines_compact_gauge_test
#print axioms SAQG.Causal.dressed_cut_kernel_outgoing_constraint
#print axioms SAQG.Causal.dressed_l2_representative_annihilated
#print axioms SAQG.Causal.equatorial_star_sum
#print axioms SAQG.Causal.exact_source_three_cut_defect_factor
#print axioms SAQG.Causal.four_tip_constraints_commute_on_smooth_core
#print axioms SAQG.Causal.four_tip_constraints_joint_kernel
#print axioms SAQG.Causal.fourierStepUnitary
#print axioms SAQG.Causal.fourier_step_has_square_generator
#print axioms SAQG.Causal.fourier_step_square_domain
#print axioms SAQG.Causal.frame_family_unique
#print axioms SAQG.Causal.frame_measurements_agree
#print axioms SAQG.Causal.framed_step_composes
#print axioms SAQG.Causal.gaussian_abel_evaluation
#print axioms SAQG.Causal.heightDividedKernel_diagonal
#print axioms SAQG.Causal.kernel_limit_exact
#print axioms SAQG.Causal.limiting_lateral_defect
#print axioms SAQG.Causal.only_light_pair
#print axioms SAQG.Causal.packet_endpoint_minimum
#print axioms SAQG.Causal.phase_lipschitz_on_momentum_square
#print axioms SAQG.Causal.polar_q_constant
#print axioms SAQG.Causal.polar_star_sum
#print axioms SAQG.Causal.pulse_bounds_integrated
#print axioms SAQG.Causal.pulse_point_bounds
#print axioms SAQG.Causal.raw_is_tagged_term
#print axioms SAQG.Causal.reducedUnitary_semigroup
#print axioms SAQG.Causal.reduced_unitary_has_square_generator
#print axioms SAQG.Causal.reduced_unitary_lipschitz_on_momentum_square
#print axioms SAQG.Causal.refine_reducedUnitary
#print axioms SAQG.Causal.refined_adds
#print axioms SAQG.Causal.refined_tangent
#print axioms SAQG.Causal.refined_unique
#print axioms SAQG.Causal.refinement_converges
#print axioms SAQG.Causal.ring_sum_invariant
#print axioms SAQG.Causal.source_readout
#print axioms SAQG.Causal.spacelike_determinant
#print axioms SAQG.Causal.tip_rows_left_inverse
#print axioms SAQG.Causal.wedge_angle_derivative
#print axioms SAQG.Causal.weyl_composition
#print axioms SAQG.Causal.zero_covariance_packet
#print axioms SAQG.Causal.Section12.kick_propagated_coordinate
#print axioms SAQG.Causal.Section12.pulse_expectation_shift
#print axioms SAQG.Causal.Section12.charge_normalized_measured_shift
#print axioms SAQG.Causal.Section12.closed_joint_uncertainty
#print axioms SAQG.Causal.Section12.closed_normalized_minimax

#print axioms SAQG.Causal.FacetTransport.CompactTilt.actual_V_transverse
#print axioms SAQG.Causal.FacetTransport.CompactTilt.arbitrary_compact_tilt
#print axioms SAQG.Causal.FacetTransport.CompactTilt.cap_tangent_actual
#print axioms SAQG.Causal.FacetTransport.CompactTilt.internal_tangent_actual
#print axioms SAQG.Causal.FacetTransport.CompactTilt.actual_compact_spacelike_system
#print axioms SAQG.Causal.FacetTransport.CompactTilt.arbitrarily_close_compact_metric
#print axioms SAQG.Causal.Section12.unique_equal_time_cut
