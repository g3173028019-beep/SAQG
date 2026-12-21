import Gravity.Section09HamiltonDirectPackedComponents
import Gravity.Section09HamiltonDirectForwardAtlas
import Gravity.Section09HamiltonSupportedKernel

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

abbrev PackedForwardComponents :=
  (MovingInput×(Fin 4→MovingInput)) ×
    ((MovingInput×MovingInput) ×
      ((Fin 4→Fin 4→ℝ) × ((Fin 4→Fin 4→ℝ)×(ℝ×ℝ))))

def assemblePackedForwardComponents (f : PackedForwardComponents) : NativeForwardArray :=
  fun k=>match k with
    | .movedX (none,j)=>rawNativeForwardRead f.1.1 j
    | .movedX (some i,j)=>rawNativeForwardRead (f.1.2 i) j
    | .nativeMark (false,j)=>rawNativeForwardRead f.2.1.1 j
    | .nativeMark (true,j)=>rawNativeForwardRead f.2.1.2 j
    | .jac (i,j)=>f.2.2.1 i j
    | .exterior (i,j)=>f.2.2.2.1 i j
    | .exteriorMark=>f.2.2.2.2.1
    | .window=>f.2.2.2.2.2

private theorem assemblePackedForwardComponents_smooth : ContDiff ℝ ∞ assemblePackedForwardComponents := by
  apply contDiff_pi.mpr
  intro k
  cases k with
  | movedX ij =>
    obtain ⟨i,j⟩ := ij
    cases i with
    | none => exact (rawNativeForwardRead_smooth j).comp contDiff_fst.fst
    | some i =>
      exact (rawNativeForwardRead_smooth j).comp
        ((contDiff_apply ℝ (fun _ : Fin 4=>MovingInput) i).comp contDiff_fst.snd)
  | nativeMark ij =>
    obtain ⟨i,j⟩ := ij
    cases i with
    | false => exact (rawNativeForwardRead_smooth j).comp contDiff_snd.fst.fst
    | true => exact (rawNativeForwardRead_smooth j).comp contDiff_snd.fst.snd
  | jac ij => exact (contDiff_apply_apply ℝ ij.1 ij.2).comp contDiff_snd.snd.fst
  | exterior ij => exact (contDiff_apply_apply ℝ ij.1 ij.2).comp contDiff_snd.snd.snd.fst
  | exteriorMark => exact contDiff_snd.snd.snd.snd.fst
  | window => exact contDiff_snd.snd.snd.snd.snd

def packedForwardComponents (X₀ : MovingInput→MovingInput) (χ : TorusCover→ℝ)
    (w : ForwardJetPair×TorusCover) : PackedForwardComponents :=
  let a := w.1.1
  let b := w.1.2
  let x := w.2
  let y := packedMoveAt a x
  let ext := decodeHamiltonPhysical (packedForwardExteriorRead (packedFirstValue a))
  ((packedNativeValue X₀ y b,fun i=>packedNativeDirection X₀ y b (d i)),
    ((packedNativeValue X₀ x a,packedNativeDirection X₀ x a (d 3)),
      (packedNativeJacobian a,(ext.1,ext.2,χ x))))

private theorem assemblePackedForwardComponents_exact (X₀ : MovingInput→MovingInput) (χ : TorusCover→ℝ) :
    assemblePackedForwardComponents ∘ packedForwardComponents X₀ χ =
      fun w : ForwardJetPair×TorusCover=>packedNativeForwardTable X₀ χ w.1.1 w.1.2 w.2 := by
  funext w k
  cases k <;> rfl

attribute [local irreducible] packedNativeValue packedNativeDirection rawNativeForwardRead packedNativeJacobian

theorem original_packed_actual_finite_table_smoothAt
    (X₀ : MovingInput→MovingInput) (χ : TorusCover→ℝ) (z : ForwardJetPair×TorusCover)
    (h : ContDiffAt ℝ ∞ χ z.2)
    (X : ContDiffAt ℝ ∞ X₀ (hNormalizedSite z.2))
    (Y : ContDiffAt ℝ ∞ X₀ (hNormalizedSite (packedMoveAt z.1.1 z.2))) :
    ContDiffAt ℝ ∞ (fun w : ForwardJetPair×TorusCover=>packedNativeForwardTable X₀ χ w.1.1 w.1.2 w.2) z := by
  let Bg := fun w : ForwardJetPair×TorusCover=>(w.2,w.1.1)
  let Mv := fun w : ForwardJetPair×TorusCover=>(packedMoveAt w.1.1 w.2,w.1.2)
  have a : ContDiff ℝ ∞ (fun w : ForwardJetPair×TorusCover=>w.1.1) := contDiff_fst.fst
  have bg : ContDiff ℝ ∞ Bg := contDiff_snd.prodMk a
  have mv0 : ContDiff ℝ ∞ (fun w : ForwardJetPair×TorusCover=>packedMoveAt w.1.1 w.2) :=
    contDiff_snd.add ((packedForwardAxisRead.toContinuousLinearMap.contDiff.comp valueRead_smooth).comp a)
  have mv : ContDiff ℝ ∞ Mv := mv0.prodMk contDiff_fst.snd
  have v₀ := (packedNativeValue_smoothAt X₀ (Bg z) X).comp z bg.contDiffAt
  have v₁ := (packedNativeValue_smoothAt X₀ (Mv z) Y).comp z mv.contDiffAt
  have d₀ := (packedNativeDir_smoothAt X₀ (Bg z) (d 3) X).comp z bg.contDiffAt
  have d₁ : ContDiffAt ℝ ∞ (fun w : ForwardJetPair×TorusCover=>
      fun i : Fin 4=>packedNativeDirection X₀ (Mv w).1 (Mv w).2 (d i)) z :=
    contDiffAt_pi.mpr (fun i=>(packedNativeDir_smoothAt X₀ (Mv z) (d i) Y).comp z mv.contDiffAt)
  have j : ContDiffAt ℝ ∞ (fun w : ForwardJetPair×TorusCover=>
      fun i j : Fin 4=>packedNativeJacobian w.1.1 i j) z :=
    contDiffAt_pi.mpr (fun i=>contDiffAt_pi.mpr (fun j=>((packedNativeJacobian_smooth i j).comp a).contDiffAt))
  have b : ContDiffAt ℝ ∞ (fun w : ForwardJetPair×TorusCover=>
      fun i j : Fin 4=>(decodeHamiltonPhysical (packedForwardExteriorRead (packedFirstValue w.1.1))).1 i j) z :=
    contDiffAt_pi.mpr (fun i=>contDiffAt_pi.mpr (fun j=>((exterior_read_smooth i j).comp a).contDiffAt))
  have c : ContDiffAt ℝ ∞ (fun w : ForwardJetPair×TorusCover=>w.1.1 (none,.inr none)) z :=
    ((contDiff_apply ℝ (fun _ : JetSlot PackedSectionSlot=>ℝ) (none,.inr none)).comp a).contDiffAt
  have coeff : ContDiffAt ℝ ∞ (packedForwardComponents X₀ χ) z :=
    (v₁.prodMk d₁).prodMk ((v₀.prodMk d₀).prodMk (j.prodMk (b.prodMk (c.prodMk (h.comp z contDiff_snd.contDiffAt)))))
  rw [←assemblePackedForwardComponents_exact]
  exact assemblePackedForwardComponents_smooth.contDiffAt.comp z coeff

def packedLocalInteriorKernel (p : ChartParameters) (X₀ : MovingInput→MovingInput) : ForwardAtlasKernel :=
  fun z r=>nativeHamiltonForwardRow p (physicalOutputRow r)
    (packedNativeForwardTable X₀ (fun _=>1) z.1.1 z.1.2 z.2)

theorem original_packed_native_forward_extension_on_real_compact
    (p : ChartParameters) (X₀ : MovingInput→MovingInput) (V C : Set (ForwardJetPair×TorusCover))
    (hV : IsOpen V) (hC : IsCompact C) (inV : C⊆V)
    (D : Set MovingInput) (M : Set (MovingInput×MovingInput))
    (F : SmoothPhysicalProfileChart p D) (hM : IsOpen M)
    (m : ContDiffOn ℝ ∞ (movingActualMark p) M)
    (x : ∀ z∈V,ContDiffAt ℝ ∞ X₀ (hNormalizedSite z.2))
    (y : ∀ z∈V,ContDiffAt ℝ ∞ X₀ (hNormalizedSite (packedMoveAt z.1.1 z.2)))
    (phys : ∀ z∈V,packedNativeForwardTable X₀ (fun _=>1) z.1.1 z.1.2 z.2∈hForwardDomain D M) :
    ∃ Fext : ForwardAtlasKernel, ContDiff ℝ ∞ Fext ∧ EqOn Fext (packedLocalInteriorKernel p X₀) C := by
  apply original_finite_kernel_extension_at_active_compact_range V C hV hC inV
  apply contDiffOn_pi.mpr
  intro r
  exact (original_native_forward_finite_kernel_smooth p D M F hM m (physicalOutputRow r)).comp
    (fun z hz=>(original_packed_actual_finite_table_smoothAt X₀ (fun _=>1) z
      contDiffAt_const (x z hz) (y z hz)).contDiffWithinAt) phys

#print axioms original_packed_actual_finite_table_smoothAt
#print axioms original_packed_native_forward_extension_on_real_compact
end SAQG.Sections.Gravity.Hamilton09
