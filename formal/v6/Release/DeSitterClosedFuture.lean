import Release.DeSitterSpatialCone
import Release.MinkowskiCausalVolterra
import Mathlib.Topology.Maps.Proper.Basic

/-! For compact spatial initial support, the literal de Sitter causal
future is closed relative to the conformal patch (or any closed time
slab in it). This is the support domain for the true vector-mass integral. -/
namespace SAQG.Release.ConformalScalarKG
open Set MinkowskiCausalVolterra
noncomputable section
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

omit [NormedSpace ℝ E] [MeasurableSpace E] in
theorem compact_future_closed (S : Set E) (hS : IsCompact S) : IsClosed (future S) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let C : Set ((ℝ×E)×S) := {z | ‖z.1.2-(z.2:E)‖≤z.1.1}
  have hC : IsClosed C := isClosed_le (by fun_prop) (by fun_prop)
  have he : Prod.fst '' C = future S := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.2,q.2.2,hq⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨⟨z,⟨y,hy⟩⟩,h,rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace C hC

variable [CompleteSpace E]

omit [MeasurableSpace E] in
theorem conformal_future_patch_closed (S : Set E) (hS : IsCompact S) :
    IsClosed {z : {z : ℝ×E // z.1<1} | ∃ y∈S, conformalReach 0 z.val.1 y z.val.2} := by
  have he : {z : {z : ℝ×E // z.1<1} | ∃ y∈S, conformalReach 0 z.val.1 y z.val.2} =
      Subtype.val ⁻¹' (future S) := by
    ext z
    change (∃ y∈S, conformalReach 0 z.val.1 y z.val.2) ↔ (∃ y∈S, ‖z.val.2-y‖≤z.val.1)
    simp only [conformal_reach_iff z.2,sub_zero]
  rw [he]
  exact (compact_future_closed S hS).preimage continuous_subtypeVal

#print axioms compact_future_closed
#print axioms conformal_future_patch_closed
end
end SAQG.Release.ConformalScalarKG
