import Gravity.Section09HamiltonDirectForwardMatchedAtlas
import Gravity.Section09HamiltonPackedDonorRepresentatives

/-! The padded donor chart is not required to carry its own positive
atlas weight. Its genuinely guarded native representative may be
compared with the true selected active output representative. -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1200
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9.RingMask

private def geometricOverlapBall (c : Coord) (r : ℝ) (rpos : 0<r) (small : r<1/2) :
    NativeMaskChart (fun _ : Unit=>(univ : Set Coord)) :=
  ⟨(),c,⟨r/2,r,by positivity,half_lt_self rpos⟩,small,subset_univ _⟩

theorem original_padded_centered_native_overlap
    (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (f : PackedForwardField) (sf : ContDiff ℝ ∞ f)
    (per : Function.Periodic f angularCoverTranslation)
    (c c' : Coord) (center : c∈normalizedRing) (center' : c'∈normalizedRing)
    (r r' : ℝ) (rp : 0<r) (rp' : 0<r') (rs : r<1/2) (rs' : r'<1/2)
    (x : Coord) (k l : Lattice)
    (hk : x-latticeVector k∈closedBall c r) (hl : x-latticeVector l∈closedBall c' r')
    (R R' : MovingInput→CorrectionBackgroundProfile) (V V' : Set MovingInput)
    (a : (currentPackedForwardSite p X₀ f R).Valid V)
    (b : (currentPackedForwardSite p X₀ f R').Valid V')
    (q : hNormalizedSite (x-latticeVector k)∈V)
    (w : hNormalizedSite (packedNativeAxialCover f (x-latticeVector k))∈V)
    (q' : hNormalizedSite (x-latticeVector l)∈V')
    (w' : hNormalizedSite (packedNativeAxialCover f (x-latticeVector l))∈V')
    (reference : ∀ y : Coord,y∈closedBall c r ∨ y∈closedBall c' r' →
      (∀ᶠ z in 𝓝 (hNormalizedSite y), X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)) ∧
      (∀ᶠ z in 𝓝 (hNormalizedSite (packedNativeAxialCover f y)),
        X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z))) :
    packedActualPhysicalPair p X₀ f (x-latticeVector k)=packedActualPhysicalPair p X₀ f (x-latticeVector l) :=
  original_ring_centered_physical_overlap_from_two_valid_sites p X₀ f sf per
    (geometricOverlapBall c r rp rs) (geometricOverlapBall c' r' rp' rs')
    center center' x k l hk hl R R' V V' a b q w q' w' reference

variable {ι : Type*} {K : Set Coord}

theorem original_padded_native_forward_matches_selected
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (χ : PhysicalTargetWeight)
    (part : ∀ x,χ.value x≠0→∑ C∈N.charts,atlasWeight O N C x=1)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput) (f : PackedForwardField)
    (sf : ContDiff ℝ ∞ f) (per : Function.Periodic f angularCoverTranslation)
    (centered : ∀ C∈N.charts,C.center∈normalizedRing)
    (R : NativeMaskChart O→MovingInput→CorrectionBackgroundProfile)
    (collar : NativeMaskChart O→Set MovingInput)
    (valid : ∀ C∈N.charts,(currentPackedForwardSite p X₀ f (R C)).Valid (collar C))
    (sites : ∀ C∈N.charts,∀ q∈closedBall C.center C.bump.rOut,
      hNormalizedSite q∈collar C ∧ hNormalizedSite (packedNativeAxialCover f q)∈collar C)
    (activeRef : ∀ C∈N.charts,∀ q∈closedBall C.center C.bump.rOut,
      (∀ᶠ z in 𝓝 (hNormalizedSite q), X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)) ∧
      (∀ᶠ z in 𝓝 (hNormalizedSite (packedNativeAxialCover f q)),
        X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)))
    (c : Coord) (cRing : c∈normalizedRing) (r : ℝ) (rp : 0<r) (rs : r<1/2)
    (R₀ : MovingInput→CorrectionBackgroundProfile) (V : Set MovingInput)
    (Vreg : (currentPackedForwardSite p X₀ f R₀).Valid V)
    (padRef : ∀ q∈closedBall c r,
      (∀ᶠ z in 𝓝 (hNormalizedSite q), X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)) ∧
      (∀ᶠ z in 𝓝 (hNormalizedSite (packedNativeAxialCover f q)),
        X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)))
    (x : Coord) (k : Lattice) (pad : x-latticeVector k∈closedBall c r) (active : χ.value x≠0)
    (q : hNormalizedSite (x-latticeVector k)∈V)
    (w : hNormalizedSite (packedNativeAxialCover f (x-latticeVector k))∈V) :
    encodeHamiltonPhysical (packedActualPhysicalPair p X₀ f (x-latticeVector k)) =
      physicalForwardAtRepresentative O N χ part p X₀ f x := by
  let ex := original_direct_forward_has_active_representative O N x (part x active)
  let C := Classical.choose ex
  let l := Classical.choose (Classical.choose_spec ex)
  have h : IsActiveForwardRepresentative O N x C l := Classical.choose_spec (Classical.choose_spec ex)
  obtain ⟨qa,wa⟩ := sites C h.1 _ h.2.1
  have E := original_padded_centered_native_overlap p X₀ f sf per
    c C.center cRing (centered C h.1) r C.bump.rOut rp
    (C.bump.rIn_pos.trans C.bump.rIn_lt_rOut) rs C.small x k l pad h.2.1 R₀ (R C)
    V (collar C) Vreg (valid C h.1) q w qa wa
    (fun y Y=>Y.elim (padRef y) (activeRef C h.1 y))
  rw [physicalForwardAtRepresentative,dite_eq_left active]
  exact congrArg encodeHamiltonPhysical E

#print axioms original_padded_centered_native_overlap
#print axioms original_padded_native_forward_matches_selected
end SAQG.Sections.Gravity.Hamilton09
