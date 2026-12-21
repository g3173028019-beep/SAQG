import Causal.SourceHeightAlgebraicMeshBound
import Causal.ActualAllHeightRefinement

/-! Actual measured source-path instantiation of the exact mesh-squared
TeX §12 interval error bound. -/
namespace SAQG.Causal
noncomputable section

namespace FacetTransport

theorem actual_height_refinement_algebraic_mesh_squared (c : ℝ) (hc : 0<c) (anch : RegisteredOpenHinge→ℝ)
    {b : Bool} {x y δ : ℝ} (X : 1≤x) (Y : y≤3) (P : ActualPositiveHeightPath b x y)
    (mesh : P.toTimePartition.fine δ) :
    let C := actualRefinementClockCoeff c hc
    let E := (sourceReferenceEquatorRat:ℝ)
    let Z := (sourceReferencePolesRat:ℝ)
    let e := refinedInterval C heightMetricA E Z x y-P.measuredTotal c anch
    0≤e ∧ e≤refinementDividedDefectBound C heightMetricA E Z*(y-x)*δ^2/3 := by
  let S := sourceReferenceStep c hc
  have H : 0<actualRefinementClockCoeff c hc :=
    div_pos (mul_pos (mul_pos (by norm_num) S.volume_pos) S.sqrtA_pos) (mul_pos (by norm_num) hc)
  simp only [actual_path_interval_total_reads_source c hc anch P X Y]
  exact actual_source_compact_algebraic_mesh_squared H height_metric_a_pos S.equator_pos S.poles_pos X Y P.toTimePartition mesh

#print axioms actual_height_refinement_algebraic_mesh_squared
end FacetTransport
end
end SAQG.Causal
