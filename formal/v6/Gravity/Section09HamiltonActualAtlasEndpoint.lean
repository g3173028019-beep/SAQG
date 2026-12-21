import Gravity.Section09HamiltonSlopeEndpoint
import Gravity.Section09HamiltonAtlasExteriorPhysical

/-! The manuscript endpoint uses the same physical periodic atlas map
for the forward law, exterior derivative and interior pieces. Decoding
the ten metric rows returns the full symmetric physical tensor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter Metric Matrix
open scoped Topology BigOperators
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.Smooth9.RingMask

theorem original_actual_Hamilton_metric_mark_pair_symmetric
    (p : ChartParameters) (X ψ : MovingInput→MovingInput) (q : MovingInput)
    (i j : Fin 4) :
    (actualHamiltonPhysicalOutput p X ψ q).1 i j =
      (actualHamiltonPhysicalOutput p X ψ q).1 j i := by
  simp only [actualHamiltonPhysicalOutput,actualMaterialTensorPullback,Matrix.of_apply]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have h : actualHamiltonMetric p X (ψ q) a b=actualHamiltonMetric p X (ψ q) b a :=
    targetPair_symm _ _ _
  rw [h,mul_comm (actualMaterialCoordinateJacobian ψ originalMaterialSpacetimeDirections
    originalMaterialSpacetimeDual q a i)]

variable {ι E F : Type*} {K : Set Coord}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

theorem original_actual_packed_atlas_Hamilton_lift {n : ℕ}
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (H : HamiltonIII113 S.graded T.graded)
    (classicalLinear : StandardBastianiLinearDifferential S.graded T.graded)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (w : PhysicalTargetWeight)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (U : Set E) (oU : IsOpen U) (Φ : E→F) (P : E→TorusCover→HamiltonPhysicalRow→ℝ)
    (forward : SmoothTameOn S.grade T.grade U Φ)
    (atlasPartition : ∀ q,w.value q≠0→∑ c∈N.charts,atlasWeight O N c q=1)
    (active : ∀ b∈U,∀ q,w.value q≠0→∀ c∈N.charts,∀ l : Lattice,
      q-latticeVector l∈closedBall c.center c.bump.rOut→atlasWeight O N c q≠0→
        encodeHamiltonPhysical (packedActualPhysicalPair p X₀ (S.read b) (q-latticeVector l))=P b q)
    (read : ∀ b∈U,∀ q,T.read (Φ b) q=w.value q • P b q+
        (1-w.value q) • packedForwardExteriorRead (S.read b q))
    (θ : Fin n→PhysicalTargetWeight)
    (partition : ∀ q,w.value q≠0→∑ i,(θ i).value q=1)
    (piece : Fin n→E→F→ₗ[ℝ]E)
    (pieceRows : ∀ x∈U,∀ k i q r,
      HasDerivAt (fun t : ℝ=>T.read (Φ (x+t • piece i x k)) q r)
        (w.value q*((θ i).value q*T.read k q r)) 0)
    (pieceTame : ∀ i,SmoothTameOn (productGrade S.grade T.grade) S.grade
      (U ×ˢ univ) (fun z : E×F=>piece i z.1 z.2))
    (exteriorStandard : StandardLinearTorusPairRoute S T S)
    (x₀ : E) (x₀U : x₀∈U)
    (fixed : StandardFixedElevenTargetMultiplication T.graded T)
    (smaller : Set TorusCover) (one : ∀ q∈smaller,w.value q=1)
    (readPhysical : ∀ x∈U,∀ q∈smaller, P x q=
      encodeHamiltonPhysical (packedActualPhysicalPair p X₀ (S.read x) q)) :
    ∀ᶠ wanted in 𝓝 (Φ x₀),∃ x∈U,∀ q∈smaller,
      packedActualPhysicalPair p X₀ (S.read x) q=decodePhysicalTargetField T wanted q := by
  let e := fun _ : E=>originalPackedExteriorCorrection S T
  have es := original_direct_packed_physical_atlas_exterior_slope S T O N w p X₀ U oU Φ P
    atlasPartition active read
  have et := original_packed_exterior_correction_is_jointly_tame S T U oU exteriorStandard
  let physical := fun x : E => packedActualPhysicalPair p X₀ (S.read x)
  let exterior := fun x : E => fun q => decodeHamiltonPhysical (packedForwardExteriorRead (S.read x q))
  refine original_section09_lift_from_same_periodic_path_slopes S.graded T H classicalLinear
    U oU Φ forward θ w partition piece e pieceRows es pieceTame et x₀ x₀U fixed
    smaller one physical exterior ?_
  intro x hx q hq
  have symmetry : ∀ i j,(physical x q).1 i j=(physical x q).1 j i :=
    original_actual_Hamilton_metric_mark_pair_symmetric _ _ _ _
  show decodeHamiltonPhysical (T.read (Φ x) q)=filledOutput w.value (physical x) (exterior x) q
  rw [read x hx, one q hq, readPhysical x hx q hq]
  simp only [one_smul,sub_self,zero_smul,add_zero,filledOutput,one q hq]
  exact original_Hamilton_decoded_eleven_equals_full_symmetric_pair _ symmetry

/-- The two uses of the partition really are the same native atlas:
the right inverse does not accept an unrelated family of weights. -/
theorem original_Hamilton_lift_same_native_atlas_partitions
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (H : HamiltonIII113 S.graded T.graded)
    (classicalLinear : StandardBastianiLinearDifferential S.graded T.graded)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (w : PhysicalTargetWeight)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (U : Set E) (oU : IsOpen U) (Φ : E→F) (P : E→TorusCover→HamiltonPhysicalRow→ℝ)
    (forward : SmoothTameOn S.grade T.grade U Φ)
    (partition : ∀ q,w.value q≠0→∑ c∈N.charts,atlasWeight O N c q=1)
    (active : ∀ b∈U,∀ q,w.value q≠0→∀ c∈N.charts,∀ l : Lattice,
      q-latticeVector l∈closedBall c.center c.bump.rOut→atlasWeight O N c q≠0→
        encodeHamiltonPhysical (packedActualPhysicalPair p X₀ (S.read b) (q-latticeVector l))=P b q)
    (read : ∀ b∈U,∀ q,T.read (Φ b) q=w.value q • P b q+
        (1-w.value q) • packedForwardExteriorRead (S.read b q))
    (piece : N.charts→E→F→ₗ[ℝ]E)
    (pieceRows : ∀ x∈U,∀ k (i : N.charts) q r,
      HasDerivAt (fun t : ℝ=>T.read (Φ (x+t • piece i x k)) q r)
        (w.value q*(atlasWeight O N i.1 q*T.read k q r)) 0)
    (pieceTame : ∀ i,SmoothTameOn (productGrade S.grade T.grade) S.grade
      (U ×ˢ univ) (fun z : E×F=>piece i z.1 z.2))
    (exteriorStandard : StandardLinearTorusPairRoute S T S)
    (x₀ : E) (x₀U : x₀∈U)
    (fixed : StandardFixedElevenTargetMultiplication T.graded T)
    (smaller : Set TorusCover) (one : ∀ q∈smaller,w.value q=1)
    (readPhysical : ∀ x∈U,∀ q∈smaller, P x q=
      encodeHamiltonPhysical (packedActualPhysicalPair p X₀ (S.read x) q)) :
    ∀ᶠ wanted in 𝓝 (Φ x₀),∃ x∈U,∀ q∈smaller,
      packedActualPhysicalPair p X₀ (S.read x) q=decodePhysicalTargetField T wanted q := by
  classical
  let e := (N.charts.equivFin).symm
  let θ (j : Fin N.charts.card) : PhysicalTargetWeight :=
    ⟨atlasWeight O N (e j).1,atlasWeight_smooth O N (e j).1,
      fun x k=>by
        change atlasWeight O N (e j).1 (x+latticeVector k)=atlasWeight O N (e j).1 x
        simp only [atlasWeight,periodicBump_periodic,atlasDenom_periodic]⟩
  have parts (q : TorusCover) (hq : w.value q≠0) : ∑ i,(θ i).value q=1 := by
    change (∑ j, atlasWeight O N (e j).1 q)=1
    exact (Equiv.sum_comp e (fun j : N.charts=>atlasWeight O N j.1 q)).trans
      ((Finset.sum_coe_sort N.charts (fun j=>atlasWeight O N j q)).trans (partition q hq))
  exact original_actual_packed_atlas_Hamilton_lift S T H classicalLinear O N w p X₀ U oU
    Φ P forward partition active read θ parts (fun i=>piece (e i))
    (fun x hx k i q r=>pieceRows x hx k (e i) q r)
    (fun i=>pieceTame (e i)) exteriorStandard x₀ x₀U fixed smaller one readPhysical

#print axioms original_Hamilton_lift_same_native_atlas_partitions
#print axioms original_actual_packed_atlas_Hamilton_lift
end SAQG.Sections.Gravity.Hamilton09
