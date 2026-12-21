import Gravity.Section09HamiltonPaddedForwardOverlap

/-! Exact paddedOverlap input of the actual periodic donor slope.
The required closed radius is R+slack, not the larger open midpoint
ball used only to take local slope germs. -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9.RingMask

variable {ι E : Type*} {K : Set Coord}
variable [AddCommGroup E] [Module ℝ E] [UniformSpace E]

namespace ValidPackedDonor

theorem original_direct_atlas_padded_overlap_input
    (D : ValidPackedDonor) (S : RealTorusCinf PackedSectionSlot E)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (χ : PhysicalTargetWeight)
    (part : ∀ x,χ.value x≠0→∑ C∈N.charts,atlasWeight O N C x=1)
    (U : Set E) (X₀ : MovingInput→MovingInput)
    (centered : ∀ C∈N.charts,C.center∈normalizedRing)
    (R : NativeMaskChart O→E→MovingInput→CorrectionBackgroundProfile)
    (collar : NativeMaskChart O→Set MovingInput)
    (valid : ∀ b∈U,∀ C∈N.charts,(currentPackedForwardSite D.L.p X₀ (S.read b) (R C b)).Valid (collar C))
    (sites : ∀ b∈U,∀ C∈N.charts,∀ q∈closedBall C.center C.bump.rOut,
      hNormalizedSite q∈collar C ∧ hNormalizedSite (packedNativeAxialCover (S.read b) q)∈collar C)
    (activeRef : ∀ b∈U,∀ C∈N.charts,∀ q∈closedBall C.center C.bump.rOut,
      (∀ᶠ z in 𝓝 (hNormalizedSite q),X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)) ∧
      (∀ᶠ z in 𝓝 (hNormalizedSite (packedNativeAxialCover (S.read b) q)),
        X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)))
    (padCenter : D.center∈normalizedRing) (radius : 0<D.radius+D.slack)
    (P : E→MovingInput→CorrectionBackgroundProfile) (V : Set MovingInput)
    (padValid : ∀ b∈U,(currentPackedForwardSite D.L.p X₀ (S.read b) (P b)).Valid V)
    (padSites : ∀ b∈U,∀ q∈closedBall D.center (D.radius+D.slack),χ.value q≠0 →
      hNormalizedSite q∈V ∧ hNormalizedSite (packedNativeAxialCover (S.read b) q)∈V)
    (padRef : ∀ b∈U,∀ q∈closedBall D.center (D.radius+D.slack),
      (∀ᶠ z in 𝓝 (hNormalizedSite q),X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)) ∧
      (∀ᶠ z in 𝓝 (hNormalizedSite (packedNativeAxialCover (S.read b) q)),
        X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z))) :
    ∀ b∈U,∀ a∈closedBall D.center (D.radius+D.slack),χ.value a≠0 →
      encodeHamiltonPhysical (packedActualPhysicalPair D.L.p X₀ (S.read b) a)=
        physicalForwardAtRepresentative O N χ part D.L.p X₀ (S.read b) a := by
  intro b hb x hp active
  have eqLat : angularCoverTranslation=torusLattice angularLattice := by
    funext i
    by_cases h : i=3 <;> simp [angularCoverTranslation,torusLattice,angularLattice,h]
  have per : Function.Periodic (S.read b) angularCoverTranslation := by
    intro z
    rw [eqLat]
    exact S.periodic b z angularLattice
  obtain ⟨q,w⟩ := padSites b hb x hp active
  simpa only [latticeVector_zero,sub_zero] using
    original_padded_native_forward_matches_selected O N χ part D.L.p X₀ (S.read b) (S.smooth b) per
      centered (fun C=>R C b) collar (valid b hb) (sites b hb) (activeRef b hb)
      D.center padCenter (D.radius+D.slack) radius D.small (P b) V (padValid b hb)
      (padRef b hb) x 0 (by simpa only [latticeVector_zero,sub_zero]) active
      (by simpa only [latticeVector_zero,sub_zero]) (by simpa only [latticeVector_zero,sub_zero])

#print axioms original_direct_atlas_padded_overlap_input
end ValidPackedDonor
end SAQG.Sections.Gravity.Hamilton09
