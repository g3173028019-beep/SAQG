import Gravity.Section09HamiltonDirectDonorRegular
import Gravity.Section09HamiltonPaddedDonorOverlapReady

/-! One actual localized pieceRows input for the direct Hamilton
application. All path slopes and regularity are obtained from the same
forward readback, unwrapped physical sites, and packed current state. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Set Filter Metric
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9.RingMask
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
variable {ι : Type*} {K : Set Coord}
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual

namespace ValidPackedDonor

theorem original_direct_atlas_donor_rows_from_same_sites
    (D : ValidPackedDonor) (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (C : NativeMaskChart O)
    (χ : PhysicalTargetWeight) (part : ∀ a,χ.value a≠0→∑ C∈N.charts,atlasWeight O N C a=1)
    (U : Set E) (oU : IsOpen U) (Fwd : E→F) (X₀ : MovingInput→MovingInput)
    (read : ∀ b∈U,∀ a,T.read (Fwd b) a=
      χ.value a • physicalForwardAtRepresentative O N χ part D.L.p X₀ (S.read b) a+
      (1-χ.value a) • packedForwardExteriorRead (S.read b a))
    (weight : ∀ a,D.wgt (hNormalizedSite a)=originalNativeTargetWeight O N C a)
    (x : E) (hx : x∈U) (k : F)
    (coord : D.L.d=d) (dual : D.dual=e)
    (ψeq : actualPackedCoordinates S id x=hActualAxialMap D.Ψ)
    (same : D.L.X=actualPackedImmersion S X₀ x)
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
    ∀ a j,HasDerivAt (fun t : ℝ=>T.read (Fwd (x+t • D.correction S T k)) a j)
      (χ.value a*(atlasWeight O N C a*T.read k a j)) 0 := by
  have axial (b : E) (a : TorusCover) :
      actualPackedCoordinates S id b (hNormalizedSite a)=
        hNormalizedSite (packedNativeAxialCover (S.read b) a) := by
    rw [original_direct_native_packed_axial,original_Hamilton_normalized_moved_site]
  have ψ : D.Ψ=packedNativeAxialCover (S.read x) := by
    funext a
    have J:=congrFun ψeq (hNormalizedSite a)
    rw [axial,original_Hamilton_normalized_moved_site] at J
    have B:=congrArg packedNativeIndex J
    simpa only [packedNativeIndex,hNormalizedSite,Smooth9.spacetimeChart.apply_symm_apply] using B.symm
  have deck (a : TorusCover) (l : Lattice) :
      D.Ψ (a+torusLattice l)=D.Ψ a+torusLattice l := by
    simp only [ψ,packedNativeAxialCover,S.periodic]
    abel
  have eqLat : angularCoverTranslation=torusLattice angularLattice := by
    funext i
    by_cases h : i=3 <;> simp [angularCoverTranslation,torusLattice,angularLattice,h]
  have activeOverlap (b : E) (hb : b∈U) (a : TorusCover) (ha : χ.value a≠0)
      (C' : NativeMaskChart O) (l : Lattice) (here : IsActiveForwardRepresentative O N a C' l) :
      encodeHamiltonPhysical (packedActualPhysicalPair D.L.p X₀ (S.read b) (a-latticeVector l))=
        physicalForwardAtRepresentative O N χ part D.L.p X₀ (S.read b) a := by
    apply original_physical_forward_selected_agrees O N χ part D.L.p X₀ (S.read b) a ha _ here
    intro C₁ C₂ l₁ l₂ h₁ h₂
    have per : Function.Periodic (S.read b) angularCoverTranslation := by
      intro q; rw [eqLat]; exact S.periodic b q angularLattice
    obtain ⟨q,Q⟩ := sites b hb C₁ h₁.1 _ h₁.2.1
    obtain ⟨r,T₀⟩ := sites b hb C₂ h₂.1 _ h₂.2.1
    exact original_ring_centered_physical_overlap_from_two_valid_sites D.L.p X₀ (S.read b)
      (S.smooth b) per C₁ C₂ (centered C₁ h₁.1) (centered C₂ h₂.1) a l₁ l₂ h₁.2.1 h₂.2.1
      (R C₁ b) (R C₂ b) (collar C₁) (collar C₂) (valid b hb C₁ h₁.1) (valid b hb C₂ h₂.1)
      q Q r T₀ (fun y h=>h.elim (activeRef b hb C₁ h₁.1 y) (activeRef b hb C₂ h₂.1 y))
  refine D.original_direct_atlas_donor_slope S T O N C χ part U oU Fwd X₀ read
    (D.original_direct_atlas_padded_overlap_input S O N χ part U X₀ centered R collar valid sites activeRef
      padCenter radius P V padValid padSites padRef)
    activeOverlap weight x hx k deck coord dual ψeq
    (fun a=>D.original_actual_packed_donor_prepared_metric_symm T k _) ?_ ?_ ?_ ?_
  · intro a A ha
    exact EventuallyEq.of_eq same.symm
  · intro a A ha
    exact EventuallyEq.of_eq same.symm
  · intro a A ha
    exact D.original_direct_packed_donor_padded_path_regular S T X₀ U oU x hx k a
      (mem_ball.mpr ((mem_closedBall.mp A).trans_lt D.radius_lt_pad)) deck ψeq same P V padValid
      (padSites x hx a A ha).1 (fun b hb=>by rw [axial]; exact (padSites b hb a A ha).2)
  · intro a hab _ _
    obtain ⟨C',hC',aC⟩:=hab
    exact original_direct_packed_off_path_regular S D.L.p X₀ x (D.correction S T k) U oU hx
      (hNormalizedSite a) (R C') (collar C') (fun b hb=>valid b hb C' hC')
      (sites x hx C' hC' a aC).1 (by rw [axial]; exact (sites x hx C' hC' a aC).2)

#print axioms original_direct_atlas_donor_rows_from_same_sites
end ValidPackedDonor
end SAQG.Sections.Gravity.Hamilton09
