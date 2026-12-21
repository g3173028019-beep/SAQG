import Gravity.Section09HamiltonDirectForwardPreparation
import Gravity.Section09HamiltonPackedCarrier

/-! Exact conversion of the ordinary periodic section jets into native
material-coordinate first jets. The fixed angular base coordinate
untwists X; there is no periodicity assertion about raw X. -/
noncomputable section
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1200
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
local notation "d" => originalMaterialSpacetimeDirections

abbrev PackedForwardJet := JetSlot PackedSectionSlot→ℝ
abbrev PackedForwardField := TorusCover→PackedSectionSlot→ℝ

def packedForwardAxisRead : (PackedSectionSlot→ℝ)→ₗ[ℝ](Fin 4→ℝ) where
  toFun a j := a (.inl (.inr j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def packedForwardMaterialRead : (PackedSectionSlot→ℝ)→ₗ[ℝ](HamiltonCoord→ℝ) where
  toFun a j := a (.inl (.inl j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def packedForwardExteriorRead (a : PackedSectionSlot→ℝ) : HamiltonPhysicalRow→ℝ :=
  fun i=>a (.inr i)

def packedNativeChart : MovingInput→L[ℝ]TorusCover :=
  spacetimeChart.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ Spacetime FieldOffsets)

@[simp] theorem packedNativeChart_site (x : TorusCover) : packedNativeChart (hNormalizedSite x)=x :=
  spacetimeChart.apply_symm_apply x

def nativeUnpackField (z : TorusCover×(PackedSectionSlot→ℝ)) : MovingInput :=
  unpackMaterialTangent z.1 (packedForwardMaterialRead z.2)

theorem original_native_unpack_field_smooth : ContDiff ℝ ∞ nativeUnpackField := by
  have E (s : HamiltonCoord) : ContDiff ℝ ∞ (fun z : TorusCover×(PackedSectionSlot→ℝ)=>
      packedForwardMaterialRead z.2 s) :=
    (contDiff_apply ℝ (fun _ : PackedSectionSlot=>ℝ) (.inl (.inl s))).comp contDiff_snd
  have Y : ContDiff ℝ ∞ (fun z : TorusCover×(PackedSectionSlot→ℝ)=>-packedMaterialAngle z.1) :=
    (((contDiff_apply ℝ (fun _ : Fin 4=>ℝ) 3).comp contDiff_fst).mul contDiff_const).neg
  have Off : ContDiff ℝ ∞ (fun z : TorusCover×(PackedSectionSlot→ℝ)=>
      fun j : Fin 13=>packedForwardMaterialRead z.2 (.inr j)) :=
    contDiff_pi.mpr (fun j=>E (.inr j))
  have L := (E (.inl 0)).prodMk ((E (.inl 1)).prodMk ((E (.inl 2)).prodMk (E (.inl 3))))
  exact L.prodMk (original_registered_slots_rotation_smooth.comp (Y.prodMk Off))

def packedNativeImmersion (X₀ : MovingInput→MovingInput) (f : PackedForwardField)
    (q : MovingInput) : MovingInput :=
  X₀ q+nativeUnpackField (packedNativeChart q,f (packedNativeChart q))

def packedNativeAxialCover (f : PackedForwardField) (x : TorusCover) : TorusCover :=
  x+packedForwardAxisRead (f x)

def packedFirstValue (a : PackedForwardJet) : PackedSectionSlot→ℝ := fun j=>a (none,j)

def packedFirstDirection (a : PackedForwardJet) (v : TorusCover) : PackedSectionSlot→ℝ :=
  fun j=>∑ i,v i*a (some i,j)

private theorem coverAxis_expansion (v : TorusCover) :
    v=∑ i,v i • coverAxis i := by
  funext j
  simp [coverAxis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem original_packed_first_direction_true (f : PackedForwardField) (x v : TorusCover) :
    packedFirstDirection (actualFirstJet f x) v=fderiv ℝ f x v := by
  conv_rhs => rw [coverAxis_expansion v]
  rw [map_sum]
  funext j
  simp [packedFirstDirection,actualFirstJet,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]

def packedNativeValue (X₀ : MovingInput→MovingInput) (x : TorusCover) (a : PackedForwardJet) : MovingInput :=
  X₀ (hNormalizedSite x)+nativeUnpackField (x,packedFirstValue a)

def packedNativeDirection (X₀ : MovingInput→MovingInput) (x : TorusCover)
    (a : PackedForwardJet) (v : MovingInput) : MovingInput :=
  fderiv ℝ X₀ (hNormalizedSite x) v+
    fderiv ℝ nativeUnpackField (x,packedFirstValue a)
      (packedNativeChart v,packedFirstDirection a (packedNativeChart v))

theorem original_packed_forward_current_material_jet
    (X₀ : MovingInput→MovingInput) (f : PackedForwardField) (x : TorusCover) (v : MovingInput)
    (h₀ : DifferentiableAt ℝ X₀ (hNormalizedSite x)) (h : DifferentiableAt ℝ f x) :
    packedNativeValue X₀ x (actualFirstJet f x)=packedNativeImmersion X₀ f (hNormalizedSite x) ∧
    packedNativeDirection X₀ x (actualFirstJet f x) v=
      fderiv ℝ (packedNativeImmersion X₀ f) (hNormalizedSite x) v := by
  have t : packedNativeChart (hNormalizedSite x)=x := packedNativeChart_site x
  have a := packedNativeChart.hasFDerivAt (x:=hNormalizedSite x)
  have F := h.hasFDerivAt.comp_continuousLinearMap_of_eq packedNativeChart t
  have G := a.prodMk F
  have U : HasFDerivAt nativeUnpackField (fderiv ℝ nativeUnpackField (x,f x))
      (packedNativeChart (hNormalizedSite x), f (packedNativeChart (hNormalizedSite x))) := by
    rw [t]
    exact (original_native_unpack_field_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have J := U.comp (hNormalizedSite x) G
  have M := (h₀.hasFDerivAt.add J).fderiv
  refine ⟨?_,?_⟩
  · change X₀ (hNormalizedSite x)+nativeUnpackField (x,f x) = _
    simp only [packedNativeImmersion,packedNativeChart_site]
  unfold packedNativeDirection
  rw [show packedFirstValue (actualFirstJet f x)=f x from rfl,original_packed_first_direction_true]
  exact (congrArg (fun L : MovingInput→L[ℝ]MovingInput=>L v) M).symm

#print axioms original_native_unpack_field_smooth
#print axioms original_packed_first_direction_true
#print axioms original_packed_forward_current_material_jet
end SAQG.Sections.Gravity.Hamilton09
