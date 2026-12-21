import Gravity.Section09HamiltonDirectForwardPhysical
import Gravity.Section09HamiltonDirectForwardWindow

/-! The forward compact extension domain is now constructed as the
literal pullback of the true metric/mark guard: native source+advanced
charts and exact current finite table. The reference enters from the
same actual fourth-jet regularity, not an independent kernel premise. -/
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
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
local notation "d" => originalMaterialSpacetimeDirections

def packedForwardBaseSite (z : ForwardJetPair×TorusCover) := hNormalizedSite z.2
def packedForwardMovedSite (z : ForwardJetPair×TorusCover) := hNormalizedSite (packedMoveAt z.1.1 z.2)
def packedForwardUnblendedTable (X₀ : MovingInput→MovingInput) (z : ForwardJetPair×TorusCover) :=
  packedNativeForwardTable X₀ (fun _=>1) z.1.1 z.1.2 z.2

def packedPhysicalForwardGuard (X₀ : MovingInput→MovingInput) (O D : Set MovingInput)
    (M : Set (MovingInput×MovingInput)) : Set (ForwardJetPair×TorusCover) :=
  (packedForwardBaseSite ⁻¹' O ∩ packedForwardMovedSite ⁻¹' O) ∩
    packedForwardUnblendedTable X₀ ⁻¹' hForwardDomain D M

theorem original_packed_physical_forward_guard_open (X₀ : MovingInput→MovingInput)
    (O D : Set MovingInput) (M : Set (MovingInput×MovingInput))
    (hO : IsOpen O) (hD : IsOpen D) (hM : IsOpen M) (X : ContDiffOn ℝ ∞ X₀ O) :
    IsOpen (packedPhysicalForwardGuard X₀ O D M) := by
  have S : ContDiff ℝ ∞ hNormalizedSite := spacetimeChart.symm.contDiff.prodMk contDiff_const
  have read : ContDiff ℝ ∞ packedFirstValue :=
    contDiff_pi.mpr (fun j=>contDiff_apply ℝ (fun _ : JetSlot PackedSectionSlot=>ℝ) (none,j))
  have y : ContDiff ℝ ∞ (fun z : ForwardJetPair×TorusCover=>packedMoveAt z.1.1 z.2) :=
    contDiff_snd.add ((packedForwardAxisRead.toContinuousLinearMap.contDiff.comp read).comp contDiff_fst.fst)
  let V := packedForwardBaseSite ⁻¹' O ∩ packedForwardMovedSite ⁻¹' O
  have Vo : IsOpen V := (hO.preimage (S.comp contDiff_snd).continuous).inter
    (hO.preimage (S.comp y).continuous)
  have T : ContinuousOn (packedForwardUnblendedTable X₀) V := by
    intro z hz
    have h₀ := (X _ hz.1).contDiffAt (hO.mem_nhds hz.1)
    have h₁ := (X _ hz.2).contDiffAt (hO.mem_nhds hz.2)
    have H := original_packed_actual_finite_table_smoothAt X₀ (fun _=>1) z contDiffAt_const h₀ h₁
    exact H.continuousAt.continuousWithinAt
  exact T.isOpen_inter_preimage Vo (original_native_forward_finite_domain_open D M hD hM)

theorem original_packed_physical_forward_guard_at_reference
    (X₀ : MovingInput→MovingInput) (f : PackedForwardField)
    (x : TorusCover) (O D : Set MovingInput) (M : Set (MovingInput×MovingInput))
    (source : hNormalizedSite x∈O)
    (moved : hNormalizedSite (packedNativeAxialCover f x)∈O)
    (X : ContDiffOn ℝ ∞ X₀ O) (hO : IsOpen O) (S : ContDiff ℝ ∞ f)
    (baseD : packedNativeImmersion X₀ f (hNormalizedSite (packedNativeAxialCover f x))∈D)
    (markM : actualMovingMarkJet (packedNativeImmersion X₀ f) (d 3) (hNormalizedSite x)∈M) :
    actualForwardParameter f x∈packedPhysicalForwardGuard X₀ O D M := by
  let q := hNormalizedSite x
  let ψ := hActualAxialMap (packedNativeAxialCover f)
  let X₁ := packedNativeImmersion X₀ f
  have F₀ := ((X _ source).contDiffAt (hO.mem_nhds source)).differentiableAt (by simp)
  have F₁ := ((X _ moved).contDiffAt (hO.mem_nhds moved)).differentiableAt (by simp)
  have table : packedForwardUnblendedTable X₀ (actualForwardParameter f x)=
      actualHamiltonFirstJet X₁ ψ ((fun _ : TorusCover=>1) ∘ packedNativeChart)
        (fun q=>(packedExteriorFields f q).1) (fun q=>(packedExteriorFields f q).2) q :=
    original_actual_packed_forward_table X₀ (fun _=>1) f x F₀ F₁
      (S.contDiffAt.differentiableAt (by simp)) (S.contDiffAt.differentiableAt (by simp))
  obtain ⟨A,B⟩ := original_actual_forward_table_base_and_mark X₁ ψ
    ((fun _ : TorusCover=>1) ∘ packedNativeChart) (fun q=>(packedExteriorFields f q).1)
    (fun q=>(packedExteriorFields f q).2) q
  change (hNormalizedSite x∈O ∧ hNormalizedSite (packedNativeAxialCover f x)∈O) ∧
    packedForwardUnblendedTable X₀ (actualForwardParameter f x)∈hForwardDomain D M
  refine ⟨⟨source,moved⟩,?_⟩
  rw [table]
  constructor
  · change hForwardMetricBase _ ∈D
    rw [A,show ψ q=hNormalizedSite (packedNativeAxialCover f x) from original_Hamilton_normalized_moved_site _ _]
    exact baseD
  · change hForwardMarkSeed _ ∈M
    rw [B]
    exact markM

theorem original_direct_forward_extension_on_constructed_guard
    (p : ChartParameters) (X₀ : MovingInput→MovingInput) (O D : Set MovingInput)
    (M : Set (MovingInput×MovingInput)) (C : Set (ForwardJetPair×TorusCover))
    (hO : IsOpen O) (hD : IsOpen D) (hM : IsOpen M) (X : ContDiffOn ℝ ∞ X₀ O)
    (F : SmoothPhysicalProfileChart p D) (m : ContDiffOn ℝ ∞ (movingActualMark p) M)
    (hC : IsCompact C) (inside : C⊆packedPhysicalForwardGuard X₀ O D M) :
    ∃ Fext : ForwardAtlasKernel, ContDiff ℝ ∞ Fext ∧ EqOn Fext (packedLocalInteriorKernel p X₀) C := by
  apply original_packed_native_forward_extension_on_real_compact p X₀
    (packedPhysicalForwardGuard X₀ O D M) C
    (original_packed_physical_forward_guard_open X₀ O D M hO hD hM X) hC inside D M F hM m
  · intro a ha; exact (X _ ha.1.1).contDiffAt (hO.mem_nhds ha.1.1)
  · intro a ha; exact (X _ ha.1.2).contDiffAt (hO.mem_nhds ha.1.2)
  · exact fun _ ha=>ha.2

#print axioms original_packed_physical_forward_guard_open
#print axioms original_packed_physical_forward_guard_at_reference
#print axioms original_direct_forward_extension_on_constructed_guard
end SAQG.Sections.Gravity.Hamilton09
