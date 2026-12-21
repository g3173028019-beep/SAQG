import Gravity.Section09HamiltonPackedCarrier
import Gravity.Section09MovingValidHamiltonPath

/-! Read the true periodic packed line in its fixed native chart.
Material, axial and exterior coordinate projections are linear in the
packed state. The physical map is still the original Hamilton filled
map, with moving-site metric, native mark and fixed output window. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Filter Matrix
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.Smooth9
open SAQG.Sections.Gravity.MaterialMarkRemainder
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual

def packedNativeIndex (q : MovingInput) : TorusCover := spacetimeChart q.1

def packedMaterialRead (S : RealTorusCinf PackedSectionSlot E) (x : E) (q : MovingInput) :
    HamiltonCoord→ℝ := fun i=>S.read x (packedNativeIndex q) (.inl (.inl i))

def packedAxialRead (S : RealTorusCinf PackedSectionSlot E) (x : E) (q : MovingInput) :
    TorusCover := fun i=>S.read x (packedNativeIndex q) (.inl (.inr i))

def packedExteriorRead (S : RealTorusCinf PackedSectionSlot E) (x : E) (q : MovingInput) :
    HamiltonPhysicalRow→ℝ := fun i=>S.read x (packedNativeIndex q) (.inr i)

def actualPackedImmersion (S : RealTorusCinf PackedSectionSlot E)
    (Xref : MovingInput→MovingInput) (x : E) (q : MovingInput) : MovingInput :=
  Xref q+unpackMaterialTangent (packedNativeIndex q) (packedMaterialRead S x q)

def actualPackedCoordinates (S : RealTorusCinf PackedSectionSlot E)
    (ψref : MovingInput→MovingInput) (x : E) (q : MovingInput) : MovingInput :=
  (spacetimeChart.symm (spacetimeChart (ψref q).1+packedAxialRead S x q),(ψref q).2)

def actualPackedExterior (S : RealTorusCinf PackedSectionSlot E)
    (B : MovingInput→MaterialSmallMatrix×ℝ) (x : E) (q : MovingInput) : MaterialSmallMatrix×ℝ :=
  B q+decodeHamiltonPhysical (packedExteriorRead S x q)

def actualPackedHamiltonOutput (S : RealTorusCinf PackedSectionSlot E)
    (p : ChartParameters) (Xref ψref : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (B : MovingInput→MaterialSmallMatrix×ℝ) (x : E) (q : MovingInput) :
    MaterialSmallMatrix×ℝ :=
  filledOutput χ (actualHamiltonPhysicalOutput p
    (actualPackedImmersion S Xref x) (actualPackedCoordinates S ψref x)) (actualPackedExterior S B x) q

private theorem packed_read_line (S : RealTorusCinf PackedSectionSlot E)
    (x v : E) (t : ℝ) (q : TorusCover) (k : PackedSectionSlot) :
    S.read (x+t • v) q k=S.read x q k+t*S.read v q k := by
  rw [map_add,map_smul]
  rfl

theorem original_packed_native_material_line
    (S : RealTorusCinf PackedSectionSlot E) (Xref : MovingInput→MovingInput)
    (x v : E) (q w : MovingInput) (t : ℝ)
    (H : packedMaterialRead S v q=packedMaterialTangent (packedNativeIndex q) w) :
    actualPackedImmersion S Xref (x+t • v) q=actualPackedImmersion S Xref x q+t • w := by
  have Q : packedMaterialRead S (x+t • v) q=
      packedMaterialRead S x q+t • packedMaterialTangent (packedNativeIndex q) w := by
    funext i
    have E := congrFun H i
    exact (packed_read_line S x v t (packedNativeIndex q) (.inl (.inl i))).trans
      (by change _+t*packedMaterialRead S v q i=_; rw [E]; rfl)
  unfold actualPackedImmersion
  rw [Q,original_packed_material_affine_line,add_assoc]

theorem original_packed_native_axial_line
    (S : RealTorusCinf PackedSectionSlot E) (ψref : MovingInput→MovingInput)
    (x v : E) (q : MovingInput) (ξ : MovingInput→Fin 4→ℝ) (t : ℝ)
    (H : packedAxialRead S v q=packedAxialLinear (ξ (actualPackedCoordinates S ψref x q))) :
    actualPackedCoordinates S ψref (x+t • v) q=
      materialAxialRetreat d ξ t (actualPackedCoordinates S ψref x q) := by
  let r := actualPackedCoordinates S ψref x q
  have Q : packedAxialRead S (x+t • v) q=packedAxialRead S x q+t • packedAxialLinear (ξ r) := by
    funext i
    have E := congrFun H i
    exact (packed_read_line S x v t (packedNativeIndex q) (.inl (.inr i))).trans
      (by change _+t*packedAxialRead S v q i=_; rw [E]; rfl)
  unfold materialAxialRetreat
  rw [original_native_axial_velocity_spacetime]
  apply Prod.ext
  · change spacetimeChart.symm (spacetimeChart (ψref q).1+packedAxialRead S (x+t • v) q) =
      spacetimeChart.symm (spacetimeChart (ψref q).1+packedAxialRead S x q)-t • nativeAxialSpacetime (ξ r)
    rw [Q,←add_assoc,original_packed_axial_affine_line]
  · change (ψref q).2=(ψref q).2-t • (0:FieldOffsets)
    rw [smul_zero,sub_zero]

private theorem decoded_exterior_line (a b : HamiltonPhysicalRow→ℝ) (t : ℝ) :
    decodeHamiltonPhysical (a+t • b)=decodeHamiltonPhysical a+t • decodeHamiltonPhysical b := by
  apply Prod.ext
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rfl

theorem original_packed_native_exterior_line
    (S : RealTorusCinf PackedSectionSlot E) (B : MovingInput→MaterialSmallMatrix×ℝ)
    (x v : E) (q : MovingInput) (b : MaterialSmallMatrix×ℝ) (t : ℝ)
    (sym : ∀ i j,b.1 i j=b.1 j i)
    (H : packedExteriorRead S v q=encodeHamiltonPhysical b) :
    actualPackedExterior S B (x+t • v) q=actualPackedExterior S B x q+t • b := by
  have Q : packedExteriorRead S (x+t • v) q=packedExteriorRead S x q+t • encodeHamiltonPhysical b := by
    funext i
    have E := congrFun H i
    exact (packed_read_line S x v t (packedNativeIndex q) (.inr i)).trans
      (by change _+t*packedExteriorRead S v q i=_; rw [E]; rfl)
  unfold actualPackedExterior
  rw [Q,decoded_exterior_line,original_Hamilton_decoded_eleven_equals_full_symmetric_pair b sym,add_assoc]

#print axioms original_packed_native_material_line
#print axioms original_packed_native_axial_line
#print axioms original_packed_native_exterior_line
end SAQG.Sections.Gravity.Hamilton09
