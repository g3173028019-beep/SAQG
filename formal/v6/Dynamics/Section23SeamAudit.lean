import Dynamics.RingSeamCurvatureStationary
import Dynamics.RingSeamOpenSmallLoads
import Dynamics.RingS2Endpoints
import Dynamics.RingSeamMeasuredWeights
import Dynamics.RingSeamOpenMeasured

/-! Source seam block end-to-end audit. Run only after each imported
physical-source statement and the strict marginal gates have independently
checked. No use of the optional asymptotic script. -/

#print axioms SAQG.Full.Dynamics.loaded_seam_global_minimum
#print axioms SAQG.Full.Dynamics.loadedSeam_logCurvature
#print axioms SAQG.Full.Dynamics.seamLog_linear_winding_cancel
#print axioms SAQG.Full.Dynamics.fixedF_logPotential_stationary_curvature
#print axioms SAQG.Full.Dynamics.singleWeakQuartet_limit
#print axioms SAQG.Full.Dynamics.RingS2.S2_marginal
#print axioms SAQG.Full.Dynamics.RingS2.H_hasSum
#print axioms SAQG.Full.Dynamics.RingS2.rapidity_schur_strict
#print axioms SAQG.Full.Dynamics.RingS2.weighted_variance_real
#print axioms SAQG.Full.Dynamics.RingS2.Φ2_strict
#print axioms SAQG.Full.Dynamics.RingS2.ratio_hasDeriv_strict
#print axioms SAQG.Full.Dynamics.RingS2.ratio_atZero
#print axioms SAQG.Full.Dynamics.RingS2.ratio_atTop
#print axioms SAQG.Full.Dynamics.RingS2.windingKOne_mul_hasDeriv
#print axioms SAQG.Full.Dynamics.RingS2.weak_seam_log_derivative_S2
#print axioms SAQG.Full.Dynamics.RingS2.weak_seam_nondegenerate_strict_minimum
#print axioms SAQG.Full.Dynamics.seamLogDifferential_perturbation
#print axioms SAQG.Full.Dynamics.axialMeasuredHeat_nearMassWindow
#print axioms SAQG.Full.Dynamics.actual_singleStation_strict_open_load_family
#print axioms SAQG.Full.Dynamics.actual_measured_seam_strict_open_window
#print axioms SAQG.Full.Dynamics.exact_open_point_fixedF_curvature
