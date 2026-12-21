import Gravity.Section09HamiltonPhysicalSliceAudit

/-! The actual periodic direction is read only on the registered
physical slice. The native donor may vary transversely; its four
measured spatial directions all lie in the slice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
local notation "d" => originalMaterialSpacetimeDirections

def HamiltonHorizontalPathRegular (p : ChartParameters) (X Y φ ψ : MovingInput→MovingInput)
    (q : MovingInput) : Prop :=
  DifferentiableAt ℝ φ q ∧ DifferentiableAt ℝ ψ q ∧
  DifferentiableAt ℝ X q ∧ DifferentiableAt ℝ Y q ∧
  DifferentiableAt ℝ X (ψ q) ∧ DifferentiableAt ℝ Y (ψ q) ∧
  (∀ i,DifferentiableAt ℝ (fun z=>movingLaboratory p z i) (X (ψ q))) ∧
  DifferentiableAt ℝ (movingU p) (X (ψ q))

theorem original_packed_physical_slice_filled_line_germ
    (S : RealTorusCinf PackedSectionSlot E) (p : ChartParameters)
    (Xref ψref X W : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (B : MovingInput→MaterialSmallMatrix×ℝ)
    (ξ : MovingInput→Fin 4→ℝ) (h : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ)
    (x v : E) (q : MovingInput) (q₀ : q∈hamiltonPhysicalSlice) :
    let ψ := actualPackedCoordinates S ψref x
    let C := actualPackedExterior S B x
    (ψ q∈hamiltonPhysicalSlice) →
    (χ q≠0 → actualPackedImmersion S Xref x =ᶠ[𝓝[hamiltonPhysicalSlice] q] X) →
    (χ q≠0 → actualPackedImmersion S Xref x =ᶠ[𝓝[hamiltonPhysicalSlice] (ψ q)] X) →
    (χ q≠0 → ∀ᶠ y in 𝓝[hamiltonPhysicalSlice] q,
      packedMaterialRead S v y=packedMaterialTangent (packedNativeIndex y) (W y)) →
    (χ q≠0 → ∀ᶠ y in 𝓝[hamiltonPhysicalSlice] (ψ q),
      packedMaterialRead S v y=packedMaterialTangent (packedNativeIndex y) (W y)) →
    (χ q≠0 → ∀ᶠ y in 𝓝[hamiltonPhysicalSlice] q,
      packedAxialRead S v y=packedAxialLinear (ξ (ψ y))) →
    (χ q≠0 → ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
      HamiltonHorizontalPathRegular p (actualPackedImmersion S Xref (x+t • v))
        (fullHamiltonMaterialLine X W t) (actualPackedCoordinates S ψref (x+t • v))
        (materialAxialRetreat d ξ t ∘ ψ) q) →
    packedExteriorRead S v q=encodeHamiltonPhysical (h q,m q) →
    (∀ i j,h q i j=h q j i) →
    (fun t=>actualPackedHamiltonOutput S p Xref ψref χ B (x+t • v) q) =ᶠ[𝓝 (0:ℝ)]
      fun t=>fullHamiltonFilledLine p X ψ W ξ χ (fun y=>(C y).1) h (fun y=>(C y).2) m t q := by
  intro ψ C r₀ bx bx' wy wy' ax reg extread sym
  have extLine (t : ℝ) : actualPackedExterior S B (x+t • v) q=C q+t • (h q,m q) :=
    original_packed_native_exterior_line S B x v q (h q,m q) t sym extread
  by_cases z : χ q=0
  · exact Eventually.of_forall fun t=>by
      simp only [actualPackedHamiltonOutput,fullHamiltonFilledLine,filledOutput,z,zero_smul,
        zero_add,sub_zero,one_smul,extLine]
      rfl
  have sameSlice (t : ℝ) : materialAxialRetreat d ξ t (ψ q)∈hamiltonPhysicalSlice := by
    change (ψ q).2=0 at r₀
    change ((ψ q)-t • materialAxialVelocity d ξ (ψ q)).2=0
    rw [original_native_axial_velocity_spacetime]
    change (ψ q).2-t • (0:FieldOffsets)=0
    rw [r₀,smul_zero,sub_zero]
  have α : Tendsto (fun t=>materialAxialRetreat d ξ t (ψ q)) (𝓝 (0:ℝ))
      (𝓝[hamiltonPhysicalSlice] (ψ q)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall sameSlice⟩
    have V := (original_material_axial_retreat_velocity d ξ (ψ q)).continuousAt.tendsto
    simpa only [materialAxialRetreat,zero_smul,sub_zero] using V
  have movedBase := α.eventually (eventually_eventually_nhdsWithin.mpr (bx' z))
  have movedDir := α.eventually (eventually_eventually_nhdsWithin.mpr (wy' z))
  filter_upwards [movedBase,movedDir,reg z] with t bx₁ wy₁ localReg
  let φ := materialAxialRetreat d ξ t ∘ ψ
  have localψ : actualPackedCoordinates S ψref (x+t • v) =ᶠ[𝓝[hamiltonPhysicalSlice] q] φ :=
    (ax z).mono (fun y H=>original_packed_native_axial_line S ψref x v y ξ t H)
  have readImm (q₁ : MovingInput)
      (G : actualPackedImmersion S Xref x =ᶠ[𝓝[hamiltonPhysicalSlice] q₁] X)
      (W₀ : ∀ᶠ y in 𝓝[hamiltonPhysicalSlice] q₁,
        packedMaterialRead S v y=packedMaterialTangent (packedNativeIndex y) (W y)) :
      actualPackedImmersion S Xref (x+t • v) =ᶠ[𝓝[hamiltonPhysicalSlice] q₁]
        fullHamiltonMaterialLine X W t := by
    filter_upwards [G,W₀] with y eq R
    exact (original_packed_native_material_line S Xref x v y (W y) t R).trans
      (congrArg (fun z : MovingInput=>z+t • W y) eq)
  obtain ⟨ca,cb,ma,mb,ga,gb,lab,comp⟩ := localReg
  have bx₂ : actualPackedImmersion S Xref x =ᶠ[𝓝[hamiltonPhysicalSlice] (φ q)] X := bx₁
  have g := original_physical_slice_metric_germ p (φ q) (sameSlice t) ga gb lab comp
    (readImm (φ q) bx₂ wy₁)
  have H := original_physical_slice_pullback_germ q q₀ ca cb localψ g
  have M := original_physical_slice_mark_germ p q q₀ ma mb (readImm q (bx z) (wy z))
  change χ q •
      (actualMaterialTensorPullback (actualPackedCoordinates S ψref (x+t • v)) d
        originalMaterialSpacetimeDual
        (actualHamiltonMetric p (actualPackedImmersion S Xref (x+t • v))) q,
        actualHamiltonMark p (actualPackedImmersion S Xref (x+t • v)) q)+
      (1-χ q) • actualPackedExterior S B (x+t • v) q = _
  rw [H,M,extLine]
  rfl

#print axioms original_packed_physical_slice_filled_line_germ
end SAQG.Sections.Gravity.Hamilton09
