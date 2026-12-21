import Gravity.Section09HamiltonPackedNativeLine

/-! The actual packed affine direction realizes the original native
compensated path as a germ, because the same physical variations are
read on the mark, coordinate and moved-metric native sites. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual
attribute [local irreducible] targetPair movingLaboratory movingU movingInv movingActualMark

private theorem packed_metric_germ
    (p : ChartParameters) {X Y : MovingInput→MovingInput} {q : MovingInput}
    (H : X=ᶠ[𝓝 q]Y) : actualHamiltonMetric p X q=actualHamiltonMetric p Y q := by
  have V (v : MovingInput) :
      targetVelocity (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) v q =
        targetVelocity (movingLaboratory p∘Y) (movingU p∘Y) (movingInv p∘Y) v q := by
    apply Prod.ext
    · funext i
      change fderiv ℝ (fun z=>movingLaboratory p (X z) i) q v =
        fderiv ℝ (fun z=>movingLaboratory p (Y z) i) q v
      have R : (fun z=>movingLaboratory p (X z) i) =ᶠ[𝓝 q]
          (fun z=>movingLaboratory p (Y z) i) :=
        H.mono (fun _ eq=>congrArg (fun w=>movingLaboratory p w i) eq)
      exact congrArg (fun M : MovingInput→L[ℝ]ℝ=>M v) R.fderiv_eq
    · change movingInv p (X q)*fderiv ℝ (movingU p∘X) q v =
        movingInv p (Y q)*fderiv ℝ (movingU p∘Y) q v
      rw [H.eq_of_nhds]
      have R : (movingU p∘X) =ᶠ[𝓝 q] (movingU p∘Y) :=
        H.mono (fun _ eq=>congrArg (movingU p) eq)
      rw [R.fderiv_eq]
  ext i j
  simp only [actualHamiltonMetric,Matrix.of_apply,inducedGram,V]

private theorem packed_mark_germ
    (p : ChartParameters) {X Y : MovingInput→MovingInput} {q : MovingInput} (H : X=ᶠ[𝓝 q]Y) :
    actualHamiltonMark p X q=actualHamiltonMark p Y q := by
  unfold actualHamiltonMark
  rw [H.eq_of_nhds,H.fderiv_eq]

private theorem packed_pullback_germ
    {φ ψ : MovingInput→MovingInput} {g h : MovingInput→MaterialSmallMatrix} {q : MovingInput}
    (H : φ=ᶠ[𝓝 q]ψ) (G : g (ψ q)=h (ψ q)) :
    actualMaterialTensorPullback φ d e g q=actualMaterialTensorPullback ψ d e h q := by
  ext i j
  simp only [actualMaterialTensorPullback,actualMaterialCoordinateJacobian,Matrix.of_apply,
    H.eq_of_nhds,H.fderiv_eq,G]

/-- Exact packed-to-native curve match. The chart-state line is affine
only in the actual fixed-site packed coordinate carrier. The original
Hamilton physical map on that line is not linearized in the statement. -/
theorem original_packed_actual_filled_line_germ
    (S : RealTorusCinf PackedSectionSlot E) (p : ChartParameters)
    (Xref ψref X W : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (B : MovingInput→MaterialSmallMatrix×ℝ)
    (ξ : MovingInput→Fin 4→ℝ) (h : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ)
    (x v : E) (q : MovingInput) :
    let ψ := actualPackedCoordinates S ψref x
    let C := actualPackedExterior S B x
    (χ q≠0 → actualPackedImmersion S Xref x =ᶠ[𝓝 q] X) →
    (χ q≠0 → actualPackedImmersion S Xref x =ᶠ[𝓝 (ψ q)] X) →
    (χ q≠0 → ∀ᶠ y in 𝓝 q,packedMaterialRead S v y=packedMaterialTangent (packedNativeIndex y) (W y)) →
    (χ q≠0 → ∀ᶠ y in 𝓝 (ψ q),packedMaterialRead S v y=packedMaterialTangent (packedNativeIndex y) (W y)) →
    (χ q≠0 → ∀ᶠ y in 𝓝 q,packedAxialRead S v y=packedAxialLinear (ξ (ψ y))) →
    packedExteriorRead S v q=encodeHamiltonPhysical (h q,m q) →
    (∀ i j,h q i j=h q j i) →
    (fun t=>actualPackedHamiltonOutput S p Xref ψref χ B (x+t • v) q) =ᶠ[𝓝 (0:ℝ)]
      fun t=>fullHamiltonFilledLine p X ψ W ξ χ (fun y=>(C y).1) h (fun y=>(C y).2) m t q := by
  intro ψ C bx bx' wy wy' ax extread sym
  have extLine (t : ℝ) : actualPackedExterior S B (x+t • v) q=C q+t • (h q,m q) :=
    original_packed_native_exterior_line S B x v q (h q,m q) t sym extread
  by_cases z : χ q=0
  · exact Eventually.of_forall fun t=>by
      simp only [actualPackedHamiltonOutput,fullHamiltonFilledLine,filledOutput,z,zero_smul,
        zero_add,sub_zero,one_smul,extLine]
      rfl
  have α : Tendsto (fun t=>materialAxialRetreat d ξ t (ψ q)) (𝓝 (0:ℝ)) (𝓝 (ψ q)) := by
    have V := (original_material_axial_retreat_velocity d ξ (ψ q)).continuousAt.tendsto
    simpa only [materialAxialRetreat,zero_smul,sub_zero] using V
  have movedBase := α.eventually (eventually_eventually_nhds.mpr (bx' z))
  have movedDir := α.eventually (eventually_eventually_nhds.mpr (wy' z))
  filter_upwards [movedBase,movedDir] with t bx₁ wy₁
  let φ := materialAxialRetreat d ξ t ∘ ψ
  have localψ : actualPackedCoordinates S ψref (x+t • v) =ᶠ[𝓝 q] φ :=
    (ax z).mono (fun y H=>original_packed_native_axial_line S ψref x v y ξ t H)
  have readImm (q₀ : MovingInput) (G : actualPackedImmersion S Xref x =ᶠ[𝓝 q₀] X)
      (W₀ : ∀ᶠ y in 𝓝 q₀,packedMaterialRead S v y=packedMaterialTangent (packedNativeIndex y) (W y)) :
      actualPackedImmersion S Xref (x+t • v) =ᶠ[𝓝 q₀] fullHamiltonMaterialLine X W t := by
    filter_upwards [G,W₀] with y eq R
    exact (original_packed_native_material_line S Xref x v y (W y) t R).trans
      (congrArg (fun z : MovingInput=>z+t • W y) eq)
  have bx₂ : actualPackedImmersion S Xref x =ᶠ[𝓝 (φ q)] X := bx₁
  have g := packed_metric_germ p (readImm (φ q) bx₂ wy₁)
  have H := packed_pullback_germ localψ g
  have M := packed_mark_germ p (readImm q (bx z) (wy z))
  change χ q •
      (actualMaterialTensorPullback (actualPackedCoordinates S ψref (x+t • v)) d e
        (actualHamiltonMetric p (actualPackedImmersion S Xref (x+t • v))) q,
        actualHamiltonMark p (actualPackedImmersion S Xref (x+t • v)) q)+
      (1-χ q) • actualPackedExterior S B (x+t • v) q = _
  rw [H,M,extLine]
  rfl

/-- First-jet readback from the actual packed curve through the already
verified valid donor derivative, not a premise about nonlinear output
values or whole-space differentials. -/
theorem original_packed_actual_donor_hamilton_rows
    (S : RealTorusCinf PackedSectionSlot E)
    (L : Moving9.Site MovingInput) (coord : L.d=d) (O : Set MovingInput) (a : L.Valid O)
    (Xref ψref Ψ : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (B : MovingInput→MaterialSmallMatrix×ℝ) (h : MovingInput→MaterialSmallMatrix)
    (m : MovingInput→ℝ) (x v : E) (q : MovingInput) :
    let ψ := actualPackedCoordinates S ψref x
    let u := actualMaterialTensorPullback Ψ d e h
    let W := L.correction u m
    let ξ := L.shift u m
    (χ q≠0 → actualPackedImmersion S Xref x =ᶠ[𝓝 q] L.X) →
    (χ q≠0 → actualPackedImmersion S Xref x =ᶠ[𝓝 (ψ q)] L.X) →
    (χ q≠0 → ∀ᶠ y in 𝓝 q,packedMaterialRead S v y=packedMaterialTangent (packedNativeIndex y) (W y)) →
    (χ q≠0 → ∀ᶠ y in 𝓝 (ψ q),packedMaterialRead S v y=packedMaterialTangent (packedNativeIndex y) (W y)) →
    (χ q≠0 → ∀ᶠ y in 𝓝 q,packedAxialRead S v y=packedAxialLinear (ξ (ψ y))) →
    packedExteriorRead S v q=encodeHamiltonPhysical (h q,m q) →
    (∀ i j,h q i j=h q j i) →
    (χ q≠0→DifferentiableAt ℝ ψ q) →
    (χ q≠0→DifferentiableAt ℝ Ψ (ψ q)) →
    (χ q≠0→RespectsMaterialCoordinatePlane ψ d e q) →
    (χ q≠0→Ψ ∘ ψ =ᶠ[𝓝 q] id) →
    (∀ y∈O,MaterialSmoothRows u y) →
    (∀ y∈O,ContDiffAt ℝ ∞ m y) →
    (χ q≠0→q∈O) → (χ q≠0→ψ q∈O) →
    (χ q≠0→∀ i j,u (ψ q) i j=u (ψ q) j i) →
    (∀ i j,HasDerivAt (fun t : ℝ=>(actualPackedHamiltonOutput S L.p Xref ψref χ B (x+t • v) q).1 i j)
       (h q i j) 0) ∧
      HasDerivAt (fun t : ℝ=>(actualPackedHamiltonOutput S L.p Xref ψref χ B (x+t • v) q).2) (m q) 0 := by
  intro ψ u W ξ bx bx' w w' sh extread sym hψ hΨ plane inv hh hm hq hs usym
  have H := original_packed_actual_filled_line_germ S L.p Xref ψref L.X W χ B ξ h m x v q
    bx bx' w w' sh extread sym
  have A := Moving9.Site.original_moving_valid_Hamilton_filled_derivative L coord O a ψ Ψ χ
    (fun y=>(actualPackedExterior S B x y).1) h (fun y=>(actualPackedExterior S B x y).2)
    m q hψ hΨ plane inv hh hm hq hs usym
  exact ⟨fun i j=>(A.1 i j).congr_of_eventuallyEq
    (H.mono fun _ eq=>congrArg (fun p : MaterialSmallMatrix×ℝ=>p.1 i j) eq),
    A.2.congr_of_eventuallyEq (H.mono fun _ eq=>congrArg Prod.snd eq)⟩

theorem original_native_Hamilton_moved_metric_line_germ
    (p : ChartParameters) (X ψ W W' : MovingInput→MovingInput)
    (ξ ξ' : MovingInput→Fin 4→ℝ) (q : MovingInput)
    (P : ContinuousAt ψ q) (A : W=ᶠ[𝓝 (ψ q)] W') (B : ξ=ᶠ[𝓝 (ψ q)] ξ') :
    (fun t : ℝ=>(actualHamiltonPhysicalOutput p (fullHamiltonMaterialLine X W t)
      (materialAxialRetreat d ξ t ∘ ψ) q).1) =ᶠ[𝓝 (0:ℝ)]
    (fun t : ℝ=>(actualHamiltonPhysicalOutput p (fullHamiltonMaterialLine X W' t)
      (materialAxialRetreat d ξ' t ∘ ψ) q).1) := by
  have D : Tendsto (fun t=>materialAxialRetreat d ξ' t (ψ q)) (𝓝 (0:ℝ)) (𝓝 (ψ q)) := by
    have H := (original_material_axial_retreat_velocity d ξ' (ψ q)).continuousAt.tendsto
    simpa only [materialAxialRetreat,zero_smul,sub_zero] using H
  filter_upwards [D.eventually (eventually_eventually_nhds.mpr A)] with t a
  have hψ : (materialAxialRetreat d ξ t ∘ ψ)=ᶠ[𝓝 q](materialAxialRetreat d ξ' t ∘ ψ) := by
    filter_upwards [B.comp_tendsto P.tendsto] with y E
    change ξ (ψ y)=ξ' (ψ y) at E
    simp [Function.comp_apply,materialAxialRetreat,materialAxialVelocity,E]
  have ax : W=ᶠ[𝓝 ((materialAxialRetreat d ξ' t ∘ ψ) q)] W' := a
  have hX : fullHamiltonMaterialLine X W t =ᶠ[𝓝 ((materialAxialRetreat d ξ' t ∘ ψ) q)]
        fullHamiltonMaterialLine X W' t :=
    ax.mono (fun y H=>congrArg (fun Z : MovingInput=>X y+t • Z) H)
  exact packed_pullback_germ hψ (packed_metric_germ p hX)

#print axioms original_native_Hamilton_moved_metric_line_germ
#print axioms original_packed_actual_filled_line_germ
#print axioms original_packed_actual_donor_hamilton_rows
end SAQG.Sections.Gravity.Hamilton09
