import Gravity.Section09HamiltonPackedAxialNormalization
/-! Actual common normalized forward and inverse. The inverse is the
already-constructed smooth periodic inverse of the very same axial
coordinate block read by the packed physical forward map. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Set Filter Function Metric
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

variable {E ACarrier : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup ACarrier] [Module ℝ ACarrier] [UniformSpace ACarrier]

private instance : CompactSpace unitCell :=
  isCompact_iff_compactSpace.mp (show IsCompact unitCell from isCompact_Icc)

theorem original_actual_main_axial_inverse_bundle
    (S : RealTorusCinf PackedSectionSlot E) (A : RealTorusCinf (Fin 4) ACarrier) (x : E)
    (small : commonPackedAxialState S A x∈packedAxialSmallSet A) :
    let Ψ:=commonPackedAxialAdvance S A x
    let Φ:=commonPackedAxialInverse S A x
    LeftInverse Φ Ψ ∧ RightInverse Φ Ψ ∧
    ContDiff ℝ ∞ (hActualAxialMap Φ) ∧ ContDiff ℝ ∞ (actualPackedCoordinates S id x) ∧
    LeftInverse (hActualAxialMap Φ) (actualPackedCoordinates S id x) ∧
    RightInverse (hActualAxialMap Φ) (actualPackedCoordinates S id x) ∧
    (∀ q,RespectsMaterialCoordinatePlane (actualPackedCoordinates S id x)
      originalMaterialSpacetimeDirections originalMaterialSpacetimeDual q) := by
  intro Ψ Φ
  obtain ⟨L,R⟩:=original_packed_axial_inverse_laws A small
  have sΨ : ContDiff ℝ ∞ Ψ := contDiff_id.add (A.smooth (commonPackedAxialState S A x))
  have sΦ : ContDiff ℝ ∞ Φ := contDiff_id.add
    (A.smooth (packedActualAxialInverse A (commonPackedAxialState S A x)))
  have eq : hActualAxialMap Ψ=actualPackedCoordinates S id x :=
    original_common_packed_axial_native_forward_is_true S A x
  have P : hActualAxialMap Φ ∘ hActualAxialMap Ψ=id := by
    rw [original_hActualAxialMap_composition,show Φ ∘ Ψ=id from funext L,original_hActualAxialMap_identity]
  have Q : hActualAxialMap Ψ ∘ hActualAxialMap Φ=id := by
    rw [original_hActualAxialMap_composition,show Ψ ∘ Φ=id from funext R,original_hActualAxialMap_identity]
  rw [←eq]
  exact ⟨L,R,original_hActualAxialMap_smooth Φ sΦ,original_hActualAxialMap_smooth Ψ sΨ,
    fun q=>congrFun P q,fun q=>congrFun Q q,original_hActualAxialMap_coordinate_plane Ψ sΨ⟩

theorem original_actual_main_axial_germ
    (S : RealTorusCinf PackedSectionSlot E) (A : RealTorusCinf (Fin 4) ACarrier) (x : E)
    (small : commonPackedAxialState S A x∈packedAxialSmallSet A) (q : MovingInput) :
    hActualAxialMap (commonPackedAxialInverse S A x) ∘ actualPackedCoordinates S id x
      =ᶠ[𝓝 q] id :=
  Eventually.of_forall (original_actual_main_axial_inverse_bundle S A x small).2.2.2.2.1

theorem original_axial_cover_displacement_le_cell
    (A : RealTorusCinf (Fin 4) ACarrier) (u : ACarrier) (q : TorusCover) :
    dist (actualDeckAdvance A u q) q ≤ ‖A.jetOnUnitCell 0 u‖ := by
  have H := ContinuousMap.norm_coe_le_norm (A.jetOnUnitCell 0 u) (fundamentalPoint q)
  change ‖iteratedFDeriv ℝ 0 (A.read u) ↑(fundamentalPoint q)‖≤_ at H
  rw [norm_iteratedFDeriv_zero] at H
  have R : A.read u q=A.read u (fundamentalPoint q) :=
    (congrArg (A.read u) (original_fundamental_point_plus_lattice q).symm).trans
      (A.periodic u (fundamentalPoint q) (fun i=>⌊q i⌋))
  rw [dist_eq_norm,actualDeckAdvance,show q+A.read u q-q=A.read u q by abel,R]
  exact H

theorem original_common_axial_two_displacements
    (S : RealTorusCinf PackedSectionSlot E) (A : RealTorusCinf (Fin 4) ACarrier) (x : E)
    (small : commonPackedAxialState S A x∈packedAxialSmallSet A)
    (ε : ℝ) (cap : ‖A.jetOnUnitCell 0 (commonPackedAxialState S A x)‖≤ε) (q : TorusCover) :
    dist (commonPackedAxialAdvance S A x q) q ≤ ε ∧
    dist (commonPackedAxialInverse S A x q) q ≤ ε := by
  have L : ∀ y,dist (commonPackedAxialAdvance S A x y) y≤ε := fun y=>
    (original_axial_cover_displacement_le_cell A (commonPackedAxialState S A x) y).trans cap
  have R := (original_packed_axial_inverse_laws A small).2 q
  have V := L (commonPackedAxialInverse S A x q)
  change commonPackedAxialAdvance S A x (commonPackedAxialInverse S A x q)=q at R
  rw [R,dist_comm] at V
  exact ⟨L q,V⟩

#print axioms original_actual_main_axial_inverse_bundle
#print axioms original_actual_main_axial_germ
#print axioms original_axial_cover_displacement_le_cell
#print axioms original_common_axial_two_displacements
end SAQG.Sections.Gravity.Hamilton09
