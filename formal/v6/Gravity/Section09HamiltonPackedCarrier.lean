import Gravity.Section09HamiltonPeriodicPack
import Gravity.Section09HamiltonPhysicalTarget
import Gravity.Section09ActualCorrectionRegisteredSlots
import Gravity.Section09HamiltonForwardAtlas

/-! The literal carrier indices and fixed-site trivialization of the
full Hamilton physical correction. The angular *base* coordinate, not
the moved immersion's angular argument, untwists the material tangent.
The axial factor is normalized by the actual spacetime chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter Matrix
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

abbrev PackedSectionSlot := (HamiltonCoord ⊕ Fin 4) ⊕ HamiltonPhysicalRow

def packedMaterialAngle (x : TorusCover) : ℝ := x 3*(2*Real.pi)

theorem original_packed_material_angle_fixed_native_site (x : TorusCover) :
    packedMaterialAngle x=cy (hNormalizedSite x) := rfl

def packedMaterialTangent (x : TorusCover) (w : MovingInput) : HamiltonCoord→ℝ
  | .inl i => originalMaterialSpacetimeDual i w
  | .inr i => originalRotateRegisteredOffsets (packedMaterialAngle x) w.2 i

def unpackMaterialTangent (x : TorusCover) (w : HamiltonCoord→ℝ) : MovingInput :=
  ( (w (.inl 0),w (.inl 1),w (.inl 2),w (.inl 3)),
    originalRotateRegisteredOffsets (-packedMaterialAngle x) (fun j=>w (.inr j)) )

theorem original_unpack_packed_material_tangent (x : TorusCover) (w : MovingInput) :
    unpackMaterialTangent x (packedMaterialTangent x w)=w := by
  apply Prod.ext
  · rcases w with ⟨⟨a,b,c,d⟩,u⟩
    rfl
  · exact original_registered_slots_rotation_inverse (packedMaterialAngle x) w.2

theorem original_pack_unpacked_material_tangent (x : TorusCover) (w : HamiltonCoord→ℝ) :
    packedMaterialTangent x (unpackMaterialTangent x w)=w := by
  funext i
  cases i with
  | inl i => fin_cases i <;> rfl
  | inr i =>
    exact congrFun (by
      simpa only [neg_neg] using
        original_registered_slots_rotation_inverse (-packedMaterialAngle x) (fun j=>w (.inr j))) i

private theorem rotate_add (y : ℝ) (u v : FieldOffsets) :
    originalRotateRegisteredOffsets y (u+v)=
      originalRotateRegisteredOffsets y u+originalRotateRegisteredOffsets y v := by
  funext i
  fin_cases i <;> simp [originalRotateRegisteredOffsets] <;> ring

private theorem rotate_smul (y a : ℝ) (u : FieldOffsets) :
    originalRotateRegisteredOffsets y (a • u)=a • originalRotateRegisteredOffsets y u := by
  funext i
  fin_cases i <;> simp [originalRotateRegisteredOffsets] <;> ring

def packedMaterialLinear (x : TorusCover) : MovingInput→ₗ[ℝ](HamiltonCoord→ℝ) where
  toFun := packedMaterialTangent x
  map_add' u v := by
    funext i
    cases i with
    | inl j => exact map_add (originalMaterialSpacetimeDual j) _ _
    | inr j => exact congrFun (rotate_add (packedMaterialAngle x) u.2 v.2) j
  map_smul' a u := by
    funext i
    cases i with
    | inl j => exact map_smul (originalMaterialSpacetimeDual j) _ _
    | inr j => exact congrFun (rotate_smul (packedMaterialAngle x) a u.2) j

def unpackMaterialLinear (x : TorusCover) : (HamiltonCoord→ℝ)→ₗ[ℝ]MovingInput where
  toFun := unpackMaterialTangent x
  map_add' u v := by
    apply Prod.ext
    · rfl
    · exact rotate_add (-packedMaterialAngle x) (fun j=>u (.inr j)) (fun j=>v (.inr j))
  map_smul' a u := by
    apply Prod.ext
    · rfl
    · exact rotate_smul (-packedMaterialAngle x) a (fun j=>u (.inr j))

theorem original_packed_material_affine_line
    (x : TorusCover) (u : HamiltonCoord→ℝ) (w : MovingInput) (t : ℝ) :
    unpackMaterialTangent x (u+t • packedMaterialTangent x w) =
      unpackMaterialTangent x u + t • w := by
  change unpackMaterialLinear x (u+t • packedMaterialLinear x w) = _
  rw [map_add,map_smul]
  exact congrArg (fun v=>unpackMaterialTangent x u+t • v) (original_unpack_packed_material_tangent x w)

theorem original_packed_material_angular_return (x : TorusCover) (w : MovingInput) :
    packedMaterialTangent (x+Pi.single (3 : Fin 4) 1) (w.1,registeredDeckOffsets w.2)=
      packedMaterialTangent x w := by
  have E : packedMaterialAngle (x+Pi.single (3 : Fin 4) 1)=packedMaterialAngle x+2*Real.pi := by
    simp [packedMaterialAngle,add_mul]
  funext i
  cases i with
  | inl i => fin_cases i <;> rfl
  | inr i =>
    exact congrFun (show
      originalRotateRegisteredOffsets (packedMaterialAngle (x+Pi.single (3 : Fin 4) 1))
        (originalRegisteredOffsetTwist w.2)=originalRotateRegisteredOffsets (packedMaterialAngle x) w.2 by
      rw [E,original_registered_slots_untwist_return]) i

def nativeAxialSpacetime (u : Fin 4→ℝ) : Spacetime := (u 0,u 1,u 2,u 3)

def packedAxialLinear : (Fin 4→ℝ)→ₗ[ℝ]TorusCover where
  toFun u := -(spacetimeChart (nativeAxialSpacetime u))
  map_add' u v := by
    change -(spacetimeChart (nativeAxialSpacetime u+nativeAxialSpacetime v))=_
    rw [map_add,neg_add]
  map_smul' a u := by
    change -(spacetimeChart (a • nativeAxialSpacetime u))=_
    rw [map_smul,smul_neg]
    rfl

theorem original_packed_axial_affine_line
    (y : TorusCover) (ξ : Fin 4→ℝ) (t : ℝ) :
    spacetimeChart.symm (y+t • packedAxialLinear ξ)=
      spacetimeChart.symm y-t • nativeAxialSpacetime ξ := by
  rw [map_add,map_smul]
  change spacetimeChart.symm y+t • spacetimeChart.symm (-spacetimeChart (nativeAxialSpacetime ξ))=_
  rw [map_neg,spacetimeChart.symm_apply_apply,smul_neg,sub_eq_add_neg]

theorem original_native_axial_velocity_spacetime
    (ξ : MovingInput→Fin 4→ℝ) (q : MovingInput) :
    materialAxialVelocity originalMaterialSpacetimeDirections ξ q=(nativeAxialSpacetime (ξ q),0) := by
  unfold materialAxialVelocity
  rw [Fin.sum_univ_four]
  simp [originalMaterialSpacetimeDirections,nativeAxialSpacetime]

def packedInteriorTangent (x : TorusCover) (w : MovingInput) (moved : Fin 4→ℝ) :
    PackedSectionSlot→ℝ
  | .inl (.inl i) => packedMaterialTangent x w i
  | .inl (.inr i) => packedAxialLinear moved i
  | .inr _ => 0

def packedInteriorLinear (x : TorusCover) :
    (MovingInput×(Fin 4→ℝ))→ₗ[ℝ](PackedSectionSlot→ℝ) where
  toFun v := packedInteriorTangent x v.1 v.2
  map_add' a b := by
    funext r
    rcases r with (i|r)
    · rcases i with (i|i)
      · exact congrFun (map_add (packedMaterialLinear x) a.1 b.1) i
      · exact congrFun (map_add packedAxialLinear a.2 b.2) i
    · exact (add_zero (0:ℝ)).symm
  map_smul' a b := by
    funext r
    rcases r with (i|r)
    · rcases i with (i|i)
      · exact congrFun (map_smul (packedMaterialLinear x) a b.1) i
      · exact congrFun (map_smul packedAxialLinear a b.2) i
    · exact (smul_zero a).symm

#print axioms original_packed_material_affine_line
#print axioms original_packed_material_angular_return
#print axioms original_packed_axial_affine_line
#print axioms original_native_axial_velocity_spacetime
end SAQG.Sections.Gravity.Hamilton09

