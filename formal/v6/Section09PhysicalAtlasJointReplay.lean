import Lean
import Section09ComposedAtlasReceipt
import Gravity.Section09HamiltonActualAmbientProjectionData
import Gravity.Section09HamiltonActualDonorPositive
import Gravity.Section09HamiltonAtlasRightIdentity
import Gravity.Section09HamiltonSameTiltReference
import Gravity.MaterialCKQuietZLaunchSolve
import Gravity.MaterialCKQuietZLaunchAnalytic
import Gravity.MaterialCKQuietZLaunchReturn

/-! Actual physical analytic chart data, direct periodic operator
and actual lifted equation are audited with the original finite z
launch in one process. Conditions remain visible in their signatures. -/
open SAQG.Sections.Gravity.Hamilton09
#print axioms original_actual_ambient_atlas_projection_data
#print axioms original_construct_actual_common_ambient_donor_family
#print axioms original_common_actual_donor_guard_window
#print axioms original_actual_current_donor_positive_on_common_window
#print axioms original_actual_atlas_differential_right_inverse
#print axioms original_section09_finite_smooth_lift_from_same_valid_window

open Lean Elab Command

private def assertAtlasEdge (caller callee : Name) : CommandElabM Unit := do
  let some c := (← getEnv).find? caller | throwError "Missing {caller}"
  let some proof := c.value? (allowOpaque := true) | throwError "Missing proof {caller}"
  unless proof.getUsedConstants.contains callee do
    throwError "Missing proof-body call {caller} -> {callee}"
  logInfo m!"VERIFIED exact proof-body call: {caller} -> {callee}"

run_cmd do
  assertAtlasEdge ``original_actual_atlas_differential_right_inverse ``actual_differential_of_forward_tame
  assertAtlasEdge ``original_actual_atlas_differential_right_inverse ``original_Hamilton_preweighted_eleven_inverse_jointly_tame
  assertAtlasEdge ``original_actual_joint_tame_right_correction_from_native_window ``original_actual_periodic_prepared_donor_tuple_jointly_tame
  assertAtlasEdge ``original_same_sites_packed_Hamilton_finite_lift ``ValidPackedDonor.original_direct_atlas_donor_rows_from_same_sites
  assertAtlasEdge ``original_section09_finite_smooth_lift_from_same_valid_window ``original_actual_forward_tame_from_registered_compact_charts
  assertAtlasEdge ``original_section09_same_actual_atlas_finite_smooth_lift ``original_actual_joint_tame_right_correction_from_native_window
