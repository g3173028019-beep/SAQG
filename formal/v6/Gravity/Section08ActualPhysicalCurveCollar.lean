import Gravity.Section08ActualRetainedEdgePathError
import Gravity.Section08SharedGeodesic

/-! The original solved short path stays in the true physical collar,
and the same path's normalized coordinate speed follows from its
actual explicit scaled tube. Neither assertion postulates a second
normal-coordinate BVP. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set Metric GeodesicBVP GeodesicEdge AffineStar ReggeInterpolation
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 600

theorem UniformChart.actual_physical_path_origin_bound {P : Type}
    (U : UniformChart P Coord) (p : P) (t : UnitParam) :
    ‖U.physicalCurve p t-U.origin p‖≤|U.scale p| *(U.A+U.R) := by
  apply U.place_bound
  let D := U.tube p
  have H := D.pos_bound D.fixed ((D.ball_iff _).mp D.fixed.property) t
  change ‖straight (0:Coord) (U.direction p) t+(U.tube p).deviation t‖≤_
  rw [D.pos_eq_fixed t]
  simpa only [D, UniformChart.tube, EdgeTube.pos, sub_zero] using H

theorem UniformChart.actual_physical_path_speed_bound {P : Type}
    (U : UniformChart P Coord) (p : P) (t : UnitParam) :
    ‖U.physicalVelocity p t‖≤|U.scale p| *(U.A+U.R) := by
  rw [UniformChart.physicalVelocity,norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (U.direction_bound p) ?_)) (abs_nonneg _)
  exact (U.tube p).solves.speed t

theorem UniformChart.actual_physical_curve_and_velocity_in_working_collar {P : Type}
    (U : UniformChart P Coord) (p : P) (Ξ : Coord→Coord) (c : Coord) (r lower : ℝ)
    (hr : ‖U.origin p-c‖+|U.scale p| *(U.A+U.R)<r)
    (bound : ∀ y∈ball c r, ‖fderiv ℝ Ξ y‖≤lower)
    (hl : 0≤lower) :
    ∀ t : UnitParam, U.physicalCurve p t∈ball c r ∧
      ‖U.retainedChartVelocity p Ξ t‖≤lower*(|U.scale p| *(U.A+U.R)) := by
  intro t
  have H : U.physicalCurve p t∈ball c r := by
    rw [mem_ball,dist_eq_norm]
    rw [show U.physicalCurve p t-c=(U.physicalCurve p t-U.origin p)+(U.origin p-c) by abel]
    exact ((norm_add_le _ _).trans (add_le_add (U.actual_physical_path_origin_bound p t) le_rfl)).trans_lt
      (by rwa [add_comm] at hr)
  exact ⟨H,(((fderiv ℝ Ξ (U.physicalCurve p t)).le_opNorm _).trans
    (mul_le_mul (bound _ H) (U.actual_physical_path_speed_bound p t) (norm_nonneg _) hl))⟩

#print axioms UniformChart.actual_physical_path_origin_bound
#print axioms UniformChart.actual_physical_path_speed_bound
#print axioms UniformChart.actual_physical_curve_and_velocity_in_working_collar
end
end SAQG.Sections.Gravity.GeodesicRescaled
