import Gravity.Section09HamiltonPackedDonorSliceGerms
import Gravity.Section09HamiltonPackedSliceSplitRows
import Gravity.Section09HamiltonPackedAxialNormalization

/-! The padded representative of the actual periodic correction gives
the original weighted physical derivative, not a postulated slope. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
open Set Filter Metric
open scoped Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual

namespace ValidPackedDonor

theorem original_packed_donor_padded_native_slope
    (D : ValidPackedDonor) (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (Xref ψref : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (B : MovingInput→MaterialSmallMatrix×ℝ) (x : E) (k : F) (a : TorusCover)
    (deck : ∀ y j,D.Ψ (y+torusLattice j)=D.Ψ y+torusLattice j)
    (here : a∈ball D.center D.paddedRadius)
    (coord : D.L.d=d) (dual : D.dual=e)
    (ψeq : actualPackedCoordinates S ψref x=hActualAxialMap D.Ψ)
    (sΨ : ContDiff ℝ ∞ (hActualAxialMap D.Ψ)) :
    let q := hNormalizedSite a
    let r := D.correction S T k
    (χ q≠0 → actualPackedImmersion S Xref x =ᶠ[𝓝[hamiltonPhysicalSlice] q] D.L.X) →
    (χ q≠0 → actualPackedImmersion S Xref x =ᶠ[𝓝[hamiltonPhysicalSlice] (hNormalizedSite (D.Ψ a))] D.L.X) →
    (χ q≠0 → ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
      HamiltonHorizontalPathRegular D.L.p (actualPackedImmersion S Xref (x+t • r))
        (fullHamiltonMaterialLine D.L.X (D.W T k) t) (actualPackedCoordinates S ψref (x+t • r))
        (materialAxialRetreat d (D.ξ T k) t ∘ hActualAxialMap D.Ψ) q) →
    (χ q≠0 → RespectsMaterialCoordinatePlane (hActualAxialMap D.Ψ) d e q) →
    (χ q≠0 → ∀ i j,D.H T k (hNormalizedSite (D.Ψ a)) i j=D.H T k (hNormalizedSite (D.Ψ a)) j i) →
    ∀ j : HamiltonPhysicalRow,
      HasDerivAt (fun t : ℝ=>encodeHamiltonPhysical
        (actualPackedHamiltonOutput S D.L.p Xref ψref χ B (x+t • r) q) j)
        (χ q*D.wgt q*T.read k a j) 0 := by
  classical
  intro q r base moved reg plane sym j
  have split := original_packed_physical_slice_split_interior_rows S D.L coord D.region D.valid
    Xref ψref (hActualAxialMap D.Φ) D.smoothΦ.continuous χ D.wgt B
    (actualNativeElevenMetric T k) (actualNativeElevenMark T k) x r q D.inside
  have HH : D.H T k=actualMaterialTensorPullback (hActualAxialMap D.Φ) d e
      (targetMetricShare D.wgt (actualNativeElevenMetric T k)) := by
    simp only [H,actualPreparedDonorMetric,coord,dual]
  have MM : D.M T k=targetMarkShare D.wgt (actualNativeElevenMark T k) := rfl
  have WW : D.W T k=extendCorrectionByZero D.region (D.L.correction
      (actualMaterialTensorPullback (hActualAxialMap D.Φ) d e
        (targetMetricShare D.wgt (actualNativeElevenMetric T k)))
      (targetMarkShare D.wgt (actualNativeElevenMark T k))) := by
    simp only [W,HH,MM]
  have XX : D.ξ T k=extendCorrectionByZero D.region (D.L.shift
      (actualMaterialTensorPullback (hActualAxialMap D.Φ) d e
        (targetMetricShare D.wgt (actualNativeElevenMetric T k)))
      (targetMarkShare D.wgt (actualNativeElevenMark T k))) := by
    simp only [ξ,HH,MM]
  have G := D.original_periodic_donor_padded_slice_germs S T k a deck here
  have Q : actualPackedCoordinates S ψref x q=hNormalizedSite (D.Ψ a) := by
    rw [ψeq,show q=hNormalizedSite a from rfl,original_Hamilton_normalized_moved_site]
  have inv : hActualAxialMap D.Φ ∘ actualPackedCoordinates S ψref x=id := by
    rw [ψeq,original_hActualAxialMap_composition,show D.Φ ∘ D.Ψ=id from funext D.left,
      original_hActualAxialMap_identity]
  have R := split (original_hamilton_normalized_site_mem_slice _)
    (Q ▸ original_hamilton_normalized_site_mem_slice (D.Ψ a)) base
    (fun hc=>by simpa only [Q] using moved hc)
    (fun _=>by rw [←WW]; exact G.1)
    (fun _=>by rw [Q,←WW]; exact G.2.1)
    (fun _=>by rw [ψeq,←XX]; exact G.2.2)
    (fun hc=>by simpa only [ψeq,WW,XX] using reg hc)
    (D.original_periodic_donor_exterior_read_zero S T k q)
    (fun _=>by rw [ψeq]; exact sΨ.differentiable (by simp) q)
    (fun _=>D.smoothΦ.differentiable (by simp) _)
    (fun hc=>by rw [ψeq]; exact plane hc) (fun _=>EventuallyEq.of_eq inv)
    (fun y _=>HH ▸ D.Hsmooth T k y)
    (fun y _=>MM ▸ (D.Msmooth T k).contDiffAt (x:=y))
    (fun hc=>by simpa only [Q,←HH] using sym hc)
  let p := decodeHamiltonPhysical (T.read k a)
  have M : actualNativeElevenMetric T k q=p.1 := by
    unfold actualNativeElevenMetric p q hNormalizedSite
    rw [spacetimeChart.apply_symm_apply]
  have N : actualNativeElevenMark T k q=p.2 := by
    unfold actualNativeElevenMark p q hNormalizedSite decodeHamiltonPhysical
    rw [spacetimeChart.apply_symm_apply]
  have E := congrFun (original_Hamilton_encode_decoded_eleven (T.read k a)) j
  rw [←E]
  rw [M,N] at R
  unfold encodeHamiltonPhysical
  cases o : physicalOutputRow j with
  | none => exact R.2
  | some ij => exact R.1 ij.1 ij.2

#print axioms original_packed_donor_padded_native_slope
end ValidPackedDonor
end SAQG.Sections.Gravity.Hamilton09
