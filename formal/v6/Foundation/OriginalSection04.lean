import Foundation.EndpointMaterialWidth
import Foundation.EndpointDirichletGraph
import Foundation.EndpointComovingSpectrum
import Foundation.PhysicalContactSpectrum
import Foundation.PlanarSelfAdjoint
import Foundation.MeasuredCutWork
import Foundation.CounterstreamPhysicalSymmetry
import Foundation.CounterstreamRetardedEstimate

/-! The actual assembled source-claim audit mode of Original §4, lines
663–813, long manuscript commit 45f0de419440aa86d08b2ddceabcf7a812ec4e9f.
This module merely audits the exact theorem providers (no restated goals). -/

open SAQG.Foundation
-- §04.01–03: registered orientation, conjugate endpoint variables,
-- the ordering correction, and the actual full-plane dilation.
#print axioms EndpointGeometry.opposite_registered_orientation
#print axioms EndpointGeometry.positive_end_bracket
#print axioms EndpointGeometry.negative_end_bracket
#print axioms EndpointGeometry.center_and_relative_brackets
#print axioms EndpointGeometry.cotangent_brackets
#print axioms EndpointGeometry.overlap_dilation
#print axioms EndpointGeometry.overlap_square_inertia
#print axioms LogPolar.halfDensity_intertwines
#print axioms LogPolar.logPolar_surjective
#print axioms GeneratorDomain.exact_planar_dilation_generator_domain
#print axioms GeneratorSquare.planar_dilation_square_graph
#print axioms PlanarSelfAdjoint.planarDilation_isSelfAdjoint
-- The actual complex Dirichlet space on a literal center circle, §04.04.
#print axioms EndpointBesselFirstRoot.actual_BesselJ0_first_positive_zero
#print axioms EndpointComplexAlignmentEnergy.actual_alignment_density_center_momentum
#print axioms EndpointDirichletGraph.original_completed_disk_alignment_cost
-- Physical area and scale transport, §04.05–07.
#print axioms AreaHilbert.areaUnitary_stronglyContinuous
#print axioms AreaHilbert.derivative_weighted_product
#print axioms EndpointGeometry.areaD_graded
#print axioms EndpointGeometry.fixedGenerator_center_first
#print axioms EndpointGeometry.fixedGenerator_momentum_first
#print axioms EndpointGeometry.area_transport_unique
#print axioms EndpointGeometry.isotropic_cubic
#print axioms EndpointGeometry.stretchGenerator_center_first
#print axioms EndpointGeometry.stretchGenerator_relative_first
#print axioms EndpointGeometry.actual_material_bracket_proper
#print axioms EndpointGeometry.actual_proper_material_connector_log
#print axioms EndpointGeometry.actual_isotropic_coordinate_vs_proper_variance
#print axioms EndpointSqueezedWidth.original_squeeze_is_normalized_and_centered
-- Exact Gaussian rank-one physical contact and measurable work, §04.08–10.
#print axioms CanonicalContact.canonicalHamiltonian_graph_exact
#print axioms PlanarSelfAdjoint.canonicalHamiltonian_isSelfAdjoint
#print axioms PhysicalContactSpectrum.angularDensity_correlation
#print axioms PhysicalContactSpectrum.prepared_contact_spectral_equivalence
#print axioms CanonicalBoundRoot.unique_prepared_bound_depth
#print axioms ContactAnalysis.physicalGapKernel_both_partial_derivatives_neg
#print axioms ContactAnalysis.binding_hasDerivAt_slip_neg
#print axioms MeasuredCutWork.matching_measured_cut_variation
#print axioms PreparedWork.gap_J_derivative_is_prepared_weight
#print axioms PreparedWork.physical_energy_J_derivatives
-- Co-moving axes, genuine finite response and compression growth, §04.11–13.
#print axioms EndpointAxisTranslation.planarAxisDilation_domain_exact
#print axioms EndpointComovingSpectrum.original_comoving_contact_full_spectrum
#print axioms CounterstreamMode.original_actual_retarded_contact_order_four
#print axioms CounterstreamMode.original_counterstream_bilateral_rate
