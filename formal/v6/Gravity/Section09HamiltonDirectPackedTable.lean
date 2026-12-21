import Gravity.Section09HamiltonDirectPackedRead
import Gravity.Section09HamiltonDirectForwardNative

/-! Literal kernel on the two sampled packed first jets. No derivative
of the moved sample as a composite is substituted for the immersion's
derivative at that site. The independent exterior block is routed intact. -/
noncomputable section
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1200
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual

def packedMoveAt (a : PackedForwardJet) (x : TorusCover) : TorusCover :=
  x+packedForwardAxisRead (packedFirstValue a)

def packedNativeJacobian (a : PackedForwardJet) (i j : Fin 4) : ℝ :=
  let v := packedNativeChart (d j)
  e i (spacetimeChart.symm (v+packedForwardAxisRead (packedFirstDirection a v)),(d j).2)

theorem original_packed_native_actual_jacobian (f : PackedForwardField) (x : TorusCover)
    (h : DifferentiableAt ℝ f x) (i j : Fin 4) :
    packedNativeJacobian (actualFirstJet f x) i j =
      actualMaterialCoordinateJacobian (hActualAxialMap (packedNativeAxialCover f))
        d e (hNormalizedSite x) i j := by
  let a := packedForwardAxisRead.toContinuousLinearMap
  have F := a.hasFDerivAt.comp x h.hasFDerivAt
  have C : HasFDerivAt (packedNativeAxialCover f)
      (ContinuousLinearMap.id ℝ TorusCover + a.comp (fderiv ℝ f x)) x :=
    (hasFDerivAt_id x).add F
  have same : spacetimeChart (hNormalizedSite x).1=x := spacetimeChart.apply_symm_apply x
  have Y := C.comp_continuousLinearMap_of_eq spacetimeChart.toContinuousLinearMap same
  have S := spacetimeChart.symm.toContinuousLinearMap.hasFDerivAt.comp (hNormalizedSite x).1 Y
  have D : DifferentiableAt ℝ (inChart spacetimeChart (packedNativeAxialCover f)) (hNormalizedSite x).1 :=
    S.differentiableAt
  change packedNativeJacobian (actualFirstJet f x) i j =
    e i (fderiv ℝ (actualAxialSpacetimeExtension (inChart spacetimeChart (packedNativeAxialCover f)))
      (hNormalizedSite x) (d j))
  rw [original_actual_spacetime_extension_derivative _ _ D,show
    fderiv ℝ (inChart spacetimeChart (packedNativeAxialCover f)) (hNormalizedSite x).1 = _ from S.fderiv]
  dsimp only [packedNativeJacobian]
  rw [original_packed_first_direction_true]
  rfl

def rawNativeForwardRead (x : MovingInput) : HamiltonCoord→ℝ
  | .inl i=>e i x
  | .inr i=>x.2 i

def packedNativeForwardTable (X₀ : MovingInput→MovingInput) (χ : TorusCover→ℝ)
    (a b : PackedForwardJet) (x : TorusCover) : NativeForwardArray :=
  let y := packedMoveAt a x
  let ext := decodeHamiltonPhysical (packedForwardExteriorRead (packedFirstValue a))
  fun k=>match k with
    | .movedX (none,j) => rawNativeForwardRead (packedNativeValue X₀ y b) j
    | .movedX (some i,j) => rawNativeForwardRead (packedNativeDirection X₀ y b (d i)) j
    | .nativeMark (false,j) => rawNativeForwardRead (packedNativeValue X₀ x a) j
    | .nativeMark (true,j) => rawNativeForwardRead (packedNativeDirection X₀ x a (d 3)) j
    | .jac (i,j) => packedNativeJacobian a i j
    | .exterior (i,j) => ext.1 i j
    | .exteriorMark => ext.2
    | .window => χ x

def packedExteriorFields (f : PackedForwardField) (q : MovingInput) : MaterialSmallMatrix×ℝ :=
  decodeHamiltonPhysical (packedForwardExteriorRead (f (packedNativeChart q)))

theorem original_actual_packed_forward_table
    (X₀ : MovingInput→MovingInput) (χ : TorusCover→ℝ)
    (f : PackedForwardField) (x : TorusCover)
    (D₀ : DifferentiableAt ℝ X₀ (hNormalizedSite x))
    (D₁ : DifferentiableAt ℝ X₀ (hNormalizedSite (packedNativeAxialCover f x)))
    (F₀ : DifferentiableAt ℝ f x) (F₁ : DifferentiableAt ℝ f (packedNativeAxialCover f x)) :
    packedNativeForwardTable X₀ χ (actualFirstJet f x)
      (actualFirstJet f (packedNativeAxialCover f x)) x =
      actualHamiltonFirstJet (packedNativeImmersion X₀ f) (hActualAxialMap (packedNativeAxialCover f))
        (χ ∘ packedNativeChart) (fun q=>(packedExteriorFields f q).1)
        (fun q=>(packedExteriorFields f q).2) (hNormalizedSite x) := by
  let y := packedNativeAxialCover f x
  have eqY : packedMoveAt (actualFirstJet f x) x=y := rfl
  have V (v : MovingInput) := original_packed_forward_current_material_jet X₀ f x v D₀ F₀
  have W (v : MovingInput) := original_packed_forward_current_material_jet X₀ f y v D₁ F₁
  funext r
  cases r with
  | movedX s =>
    rcases s with ⟨i,j⟩
    cases i with
    | none =>
      simp only [packedNativeForwardTable,eqY,actualHamiltonFirstJet,
        original_Hamilton_normalized_moved_site]
      exact congrArg (fun v=>rawNativeForwardRead v j) (W 0).1
    | some i =>
      simp only [packedNativeForwardTable,eqY,actualHamiltonFirstJet,
        original_Hamilton_normalized_moved_site]
      exact congrArg (fun v=>rawNativeForwardRead v j) (W (d i)).2
  | nativeMark s =>
    rcases s with ⟨i,j⟩
    cases i <;> simp only [packedNativeForwardTable,(V (d 3)).1,(V (d 3)).2,actualHamiltonFirstJet] <;> rfl
  | jac s =>
    rcases s with ⟨i,j⟩
    exact original_packed_native_actual_jacobian f x F₀ i j
  | exterior s =>
    rcases s with ⟨i,j⟩
    simp only [packedNativeForwardTable,actualHamiltonFirstJet,packedExteriorFields,packedNativeChart_site]
    rfl
  | exteriorMark =>
    simp only [packedNativeForwardTable,actualHamiltonFirstJet,packedExteriorFields,packedNativeChart_site]
    rfl
  | window =>
    simp only [packedNativeForwardTable,actualHamiltonFirstJet,Function.comp_apply,packedNativeChart_site]

#print axioms original_packed_native_actual_jacobian
#print axioms original_actual_packed_forward_table
end SAQG.Sections.Gravity.Hamilton09
