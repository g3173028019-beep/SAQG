import Gravity.Section09HamiltonDirectPackedTable

/-! Smoothness of the literal packed finite coefficient on physical
source/moved neighborhoods, and the exact supported extension used by
the direct forward theorem. Only these finite coefficient domains are
cut off; the physical output window still has its untouched meaning. -/
noncomputable section
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1200
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual

theorem normalizedSite_smooth : ContDiff ℝ ∞ hNormalizedSite :=
  spacetimeChart.symm.contDiff.prodMk contDiff_const

theorem valueRead_smooth : ContDiff ℝ ∞ packedFirstValue :=
  contDiff_pi.mpr (fun j=>contDiff_apply ℝ (fun _ : JetSlot PackedSectionSlot=>ℝ) (none,j))

theorem firstDir_smooth (v : TorusCover) :
    ContDiff ℝ ∞ (fun a=>packedFirstDirection a v) := by
  apply contDiff_pi.mpr
  intro j
  exact ContDiff.sum (s:=Finset.univ) fun i _=>
    contDiff_const.mul (contDiff_apply ℝ (fun _ : JetSlot PackedSectionSlot=>ℝ) (some i,j))

theorem packedNativeValue_smoothAt (X₀ : MovingInput→MovingInput)
    (z : TorusCover×PackedForwardJet) (H : ContDiffAt ℝ ∞ X₀ (hNormalizedSite z.1)) :
    ContDiffAt ℝ ∞ (fun q : TorusCover×PackedForwardJet=>packedNativeValue X₀ q.1 q.2) z := by
  have B : ContDiff ℝ ∞ (fun q : TorusCover×PackedForwardJet=>(q.1,packedFirstValue q.2)) :=
    contDiff_fst.prodMk (valueRead_smooth.comp contDiff_snd)
  exact (H.comp z (normalizedSite_smooth.comp contDiff_fst).contDiffAt).add
    (original_native_unpack_field_smooth.comp B).contDiffAt

theorem packedNativeDir_smoothAt (X₀ : MovingInput→MovingInput)
    (z : TorusCover×PackedForwardJet) (v : MovingInput) (H : ContDiffAt ℝ ∞ X₀ (hNormalizedSite z.1)) :
    ContDiffAt ℝ ∞ (fun q : TorusCover×PackedForwardJet=>packedNativeDirection X₀ q.1 q.2 v) z := by
  have B : ContDiff ℝ ∞ (fun q : TorusCover×PackedForwardJet=>(q.1,packedFirstValue q.2)) :=
    contDiff_fst.prodMk (valueRead_smooth.comp contDiff_snd)
  have J : ContDiff ℝ ∞ (fun q : TorusCover×PackedForwardJet=>
      (packedNativeChart v,packedFirstDirection q.2 (packedNativeChart v))) :=
    contDiff_const.prodMk ((firstDir_smooth (packedNativeChart v)).comp contDiff_snd)
  have W := ((original_native_unpack_field_smooth.fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞)).comp B).clm_apply J
  have V := (H.fderiv_right (by simp)).comp z (normalizedSite_smooth.comp contDiff_fst).contDiffAt
  exact (V.clm_apply (contDiffAt_const (c:=v))).add W.contDiffAt

theorem packedNativeJacobian_smooth (i j : Fin 4) : ContDiff ℝ ∞ (fun a=>packedNativeJacobian a i j) := by
  let v := packedNativeChart (d j)
  have s : ContDiff ℝ ∞ (fun a : PackedForwardJet=>v+packedForwardAxisRead (packedFirstDirection a v)) :=
    contDiff_const.add (packedForwardAxisRead.toContinuousLinearMap.contDiff.comp (firstDir_smooth v))
  exact (e i).contDiff.comp ((spacetimeChart.symm.contDiff.comp s).prodMk contDiff_const)

theorem rawNativeForwardRead_smooth (j : HamiltonCoord) :
    ContDiff ℝ ∞ (fun x=>rawNativeForwardRead x j) := by
  cases j with
  | inl i=>exact (e i).contDiff
  | inr i=>exact (contDiff_apply ℝ (fun _ : Fin 13=>ℝ) i).comp contDiff_snd

theorem exterior_read_smooth (i j : Fin 4) :
    ContDiff ℝ ∞ (fun a : PackedForwardJet=>
      (decodeHamiltonPhysical (packedForwardExteriorRead (packedFirstValue a))).1 i j) := by
  fin_cases i <;> fin_cases j <;>
    exact contDiff_apply ℝ (fun _ : JetSlot PackedSectionSlot=>ℝ) _


#print axioms packedNativeValue_smoothAt
#print axioms packedNativeDir_smoothAt
#print axioms packedNativeJacobian_smooth
end SAQG.Sections.Gravity.Hamilton09
