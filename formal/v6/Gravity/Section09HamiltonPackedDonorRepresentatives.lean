import Gravity.Section09HamiltonPackedDonorMoved
import Gravity.Section09HamiltonPackedSlicePath

/-! The padded native chart and the off-translates branch read the same
already-preweighted donor, including the actual moved material site. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Set Filter Metric
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]

namespace ValidPackedDonor

def paddedRadius (D : ValidPackedDonor) : ℝ := (D.radius+D.slack+1/2)/2

theorem radius_lt_pad (D : ValidPackedDonor) : D.radius+D.slack<D.paddedRadius := by
  unfold paddedRadius
  linarith [D.small]

private theorem pad_small (D : ValidPackedDonor) : D.paddedRadius<1/2 := by
  unfold paddedRadius
  linarith [D.small]

private theorem padded_unique (D : ValidPackedDonor) {x : TorusCover} {j : Lattice}
    (A : x∈ball D.center D.paddedRadius)
    (B : x-latticeVector j∈closedBall D.center (D.radius+D.slack)) : j=0 := by
  apply lattice_translate_unique (D.pad_small) (closedBall_subset_closedBall D.radius_lt_pad.le B)
  simpa only [latticeVector_zero,sub_zero] using ball_subset_closedBall A

private theorem donor_zero_both_at_off_ball (D : ValidPackedDonor) (T : PhysicalTarget F)
    (k : F) (x : TorusCover) (out : x∉closedBall D.center (D.radius+D.slack)) :
    D.W T k (hNormalizedSite x)=0 ∧
      D.W T k (hNormalizedSite (D.Ψ x))=0 ∧ D.ξ T k (hNormalizedSite (D.Ψ x))=0 := by
  obtain ⟨A,B⟩ := original_localized_packed_donor_displacement_support D.θ D.wgt D.projection
    D.Ψ D.Φ D.left D.right D.center D.radius D.slack D.slackNonneg D.support D.moved x out
  classical
  have H (y : TorusCover) (hy : hNormalizedSite y∉
      transportedTargetSupport (hActualAxialMap D.Φ) D.wgt) :=
    D.valid.original_split_correction_zero_off_transported_support (hActualAxialMap D.Φ)
      D.smoothΦ.continuous D.dual D.wgt (actualNativeElevenMetric T k) (actualNativeElevenMark T k) hy
  exact ⟨(H x A).1.eq_of_nhds,(H (D.Ψ x) B).1.eq_of_nhds,(H (D.Ψ x) B).2.eq_of_nhds⟩

theorem original_periodized_donor_padded_native_read
    (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) (x : TorusCover)
    (A : x∈ball D.center D.paddedRadius) :
    D.raw T k x=packedNativeDonorLocal D.Ψ (D.W T k) (D.ξ T k) x := by
  by_cases B : x∈closedBall D.center (D.radius+D.slack)
  · simpa only [latticeVector_zero,sub_zero] using
      (D.properties T k).2.2.1 x 0 (by simpa only [latticeVector_zero,sub_zero] using B)
  · have O : x∉translates D.center (D.radius+D.slack) := by
      rintro ⟨j,J⟩
      have Z := D.padded_unique A J
      rw [Z,latticeVector_zero,sub_zero] at J
      exact B J
    have Z := D.donor_zero_both_at_off_ball T k x B
    rw [(D.properties T k).2.2.2 x O]
    change 0=packedInteriorLinear x (D.W T k (hNormalizedSite x),D.ξ T k (hNormalizedSite (D.Ψ x)))
    rw [Z.1,Z.2.2]
    exact (map_zero (packedInteriorLinear x)).symm

private theorem moved_from_subtract (D : ValidPackedDonor)
    (deck : ∀ y j,D.Ψ (y+torusLattice j)=D.Ψ y+torusLattice j) (x : TorusCover) (j : Lattice) :
    D.Ψ (x-latticeVector j)=D.Ψ x-latticeVector j := by
  have J := deck (x-latticeVector j) j
  change D.Ψ (x-latticeVector j+latticeVector j)=D.Ψ (x-latticeVector j)+latticeVector j at J
  rw [sub_add_cancel] at J
  exact eq_sub_of_add_eq J.symm

private theorem material_rows_zero_from_no_moved_chart_base
    (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) (x : TorusCover)
    (deck : ∀ y j,D.Ψ (y+torusLattice j)=D.Ψ y+torusLattice j)
    (noBase : ∀ j,(D.Ψ x-latticeVector j)∈closedBall D.center (D.radius+D.slack) →
      x-latticeVector j∉closedBall D.center (D.radius+D.slack)) :
    (fun i : HamiltonCoord=>D.raw T k (D.Ψ x) (.inl (.inl i)))=0 := by
  funext i
  by_cases O : D.Ψ x∈translates D.center (D.radius+D.slack)
  · obtain ⟨j,J⟩ := O
    rw [(D.properties T k).2.2.1 (D.Ψ x) j J]
    have Z := (D.donor_zero_both_at_off_ball T k (x-latticeVector j) (noBase j J)).2.1
    rw [D.moved_from_subtract deck x j] at Z
    change packedMaterialLinear (D.Ψ x-latticeVector j)
      (D.W T k (hNormalizedSite (D.Ψ x-latticeVector j))) i=0
    rw [Z,map_zero]
    rfl
  · rw [(D.properties T k).2.2.2 _ O]
    rfl

theorem original_periodized_donor_padded_moved_material
    (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) (x : TorusCover)
    (deck : ∀ y j,D.Ψ (y+torusLattice j)=D.Ψ y+torusLattice j)
    (A : x∈ball D.center D.paddedRadius) :
    (fun i : HamiltonCoord=>D.raw T k (D.Ψ x) (.inl (.inl i))) =
      packedMaterialTangent (D.Ψ x) (D.W T k (hNormalizedSite (D.Ψ x))) := by
  by_cases Y : D.Ψ x∈closedBall D.center (D.radius+D.slack)
  · funext i
    rw [(D.properties T k).2.2.1 (D.Ψ x) 0 (by simpa only [latticeVector_zero,sub_zero] using Y),
      latticeVector_zero,sub_zero]
    rfl
  · have H := D.material_rows_zero_from_no_moved_chart_base T k x deck (fun j J E=>by
      have P := D.padded_unique A E
      rw [P,latticeVector_zero,sub_zero] at J
      exact Y J)
    rw [H,(D.donor_zero_both_at_off_ball T k (D.Ψ x) Y).1]
    exact (map_zero (packedMaterialLinear (D.Ψ x))).symm

theorem original_periodized_donor_off_translates_moved_material
    (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) (x : TorusCover)
    (deck : ∀ y j,D.Ψ (y+torusLattice j)=D.Ψ y+torusLattice j)
    (A : x∉translates D.center (D.radius+D.slack)) :
    (fun i : HamiltonCoord=>D.raw T k (D.Ψ x) (.inl (.inl i)))=0 :=
  D.material_rows_zero_from_no_moved_chart_base T k x deck (fun j _ E=>A ⟨j,E⟩)

theorem original_periodized_donor_exterior_zero
    (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) (x : TorusCover) :
    (fun i : HamiltonPhysicalRow=>D.raw T k x (.inr i))=0 := by
  funext i
  by_cases O : x∈translates D.center (D.radius+D.slack)
  · obtain ⟨j,J⟩ := O
    rw [(D.properties T k).2.2.1 x j J]
    rfl
  · rw [(D.properties T k).2.2.2 _ O]
    rfl

#print axioms original_periodized_donor_padded_native_read
#print axioms original_periodized_donor_padded_moved_material
#print axioms original_periodized_donor_off_translates_moved_material
#print axioms original_periodized_donor_exterior_zero
end ValidPackedDonor
end SAQG.Sections.Gravity.Hamilton09
