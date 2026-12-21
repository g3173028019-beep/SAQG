import Gravity.Section09HamiltonPackedSplitRows
import Gravity.Section09HamiltonPackedSlicePath

/-! Interior share on the true four-dimensional native slice.
This keeps the transverse profile and support of the zero-extended
computed correction separate from what a periodic field can read. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Filter Set Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual

private theorem original_encode_zero_slice : encodeHamiltonPhysical (0 : MaterialSmallMatrix×ℝ)=0 := by
  funext r
  cases r <;> rfl

theorem original_packed_physical_slice_split_interior_rows
    (S : RealTorusCinf PackedSectionSlot E)
    (L : Site MovingInput) (coord : L.d=d) (O : Set MovingInput) (A : L.Valid O) [DecidablePred (·∈O)]
    (Xref ψref Φ : MovingInput→MovingInput) (Φc : Continuous Φ) (χ θ : MovingInput→ℝ)
    (B : MovingInput→MaterialSmallMatrix×ℝ) (h : MovingInput→MaterialSmallMatrix)
    (m : MovingInput→ℝ) (x v : E) (q : MovingInput)
    (inside : transportedTargetSupport Φ θ⊆O) :
    let ψ := actualPackedCoordinates S ψref x
    let u := actualMaterialTensorPullback Φ d e (targetMetricShare θ h)
    let W := extendCorrectionByZero O (L.correction u (targetMarkShare θ m))
    let ξ := extendCorrectionByZero O (L.shift u (targetMarkShare θ m))
    q∈hamiltonPhysicalSlice → ψ q∈hamiltonPhysicalSlice →
    (χ q≠0 → actualPackedImmersion S Xref x =ᶠ[𝓝[hamiltonPhysicalSlice] q] L.X) →
    (χ q≠0 → actualPackedImmersion S Xref x =ᶠ[𝓝[hamiltonPhysicalSlice] (ψ q)] L.X) →
    (χ q≠0 → ∀ᶠ y in 𝓝[hamiltonPhysicalSlice] q,packedMaterialRead S v y=packedMaterialTangent (packedNativeIndex y) (W y)) →
    (χ q≠0 → ∀ᶠ y in 𝓝[hamiltonPhysicalSlice] (ψ q),packedMaterialRead S v y=packedMaterialTangent (packedNativeIndex y) (W y)) →
    (χ q≠0 → ∀ᶠ y in 𝓝[hamiltonPhysicalSlice] q,packedAxialRead S v y=packedAxialLinear (ξ (ψ y))) →
    (χ q≠0 → ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
      HamiltonHorizontalPathRegular L.p (actualPackedImmersion S Xref (x+t • v))
        (fullHamiltonMaterialLine L.X W t) (actualPackedCoordinates S ψref (x+t • v))
        (materialAxialRetreat d ξ t ∘ ψ) q) →
    packedExteriorRead S v q=0 →
    (χ q≠0→DifferentiableAt ℝ ψ q) →
    (χ q≠0→DifferentiableAt ℝ Φ (ψ q)) →
    (χ q≠0→RespectsMaterialCoordinatePlane ψ d e q) →
    (χ q≠0→Φ ∘ ψ =ᶠ[𝓝 q] id) →
    (∀ y∈O,MaterialSmoothRows u y) →
    (∀ y∈O,ContDiffAt ℝ ∞ (targetMarkShare θ m) y) →
    (χ q≠0→∀ i j,u (ψ q) i j=u (ψ q) j i) →
    (∀ i j,HasDerivAt (fun t : ℝ=>(actualPackedHamiltonOutput S L.p Xref ψref χ B (x+t • v) q).1 i j)
       (χ q*θ q*h q i j) 0) ∧
      HasDerivAt (fun t : ℝ=>(actualPackedHamiltonOutput S L.p Xref ψref χ B (x+t • v) q).2)
        (χ q*θ q*m q) 0 := by
  intro ψ u W ξ q₀ r₀ bx bx' w w' ax reg ext hψ hΦ plane inv metric mark sym
  by_cases z : χ q=0
  · simpa only [z,zero_mul] using original_packed_zero_window_interior_rows S L.p Xref ψref χ B x v q z ext
  have P := original_packed_physical_slice_filled_line_germ S L.p Xref ψref L.X W χ B ξ
    (0 : MovingInput→MaterialSmallMatrix) (0 : MovingInput→ℝ) x v q q₀
    r₀ bx bx' w w' ax reg (ext.trans original_encode_zero_slice.symm) (by intro i j; rfl)
  have markRows := (A.original_target_split_zero_extended_native_rows ψ Φ Φc e θ h m inside q
    (by simpa only [coord] using original_material_spacetime_frame_dual)
    (hψ z) (hΦ z) (by simpa only [coord] using plane z) (inv z)
    (by simpa only [coord] using metric) mark (by simpa only [coord] using sym z)).2
  have M : HasDerivAt (fun t : ℝ=>actualHamiltonMark L.p (fullHamiltonMaterialLine L.X W t) q)
      (targetMarkShare θ m q) 0 := by
    have G : (fun t : ℝ=>actualHamiltonMark L.p (fullHamiltonMaterialLine L.X W t) q) =
        (fun t : ℝ=>Moving9.Site.actualResponsePathMark L.p L.X W L.d t q) := by
      funext t
      unfold actualHamiltonMark Moving9.Site.actualResponsePathMark actualMovingMarkJet
      rw [coord]
      rfl
    rw [G]
    simpa only [coord,W,u] using markRows
  constructor
  · intro i j
    have G := original_zero_extended_Hamilton_split_metric L coord O A ψ Φ Φc θ h m inside q
      (hψ z) (hΦ z) (plane z) (inv z) metric mark (sym z) i j
    apply HasDerivAt.congr_of_eventuallyEq ?_ (P.mono fun _ E=>congrArg (fun a : MaterialSmallMatrix×ℝ=>a.1 i j) E)
    change HasDerivAt (fun t : ℝ=>χ q*
      (actualHamiltonPhysicalOutput L.p (fullHamiltonMaterialLine L.X W t)
        (materialAxialRetreat d ξ t ∘ ψ) q).1 i j+
      (1-χ q)*((actualPackedExterior S B x q).1 i j+t*0)) (χ q*θ q*h q i j) 0
    simp only [mul_zero,add_zero]
    simpa only [targetMetricShare,Matrix.smul_apply,smul_eq_mul,mul_assoc] using
      (G.const_mul (χ q)).add_const ((1-χ q)*(actualPackedExterior S B x q).1 i j)
  · apply HasDerivAt.congr_of_eventuallyEq ?_ (P.mono fun _ E=>congrArg Prod.snd E)
    change HasDerivAt (fun t : ℝ=>χ q*actualHamiltonMark L.p (fullHamiltonMaterialLine L.X W t) q+
      (1-χ q)*((actualPackedExterior S B x q).2+t*0)) (χ q*θ q*m q) 0
    simp only [mul_zero,add_zero]
    simpa only [targetMarkShare,mul_assoc] using
      (M.const_mul (χ q)).add_const ((1-χ q)*(actualPackedExterior S B x q).2)

#print axioms original_packed_physical_slice_split_interior_rows
end SAQG.Sections.Gravity.Hamilton09
