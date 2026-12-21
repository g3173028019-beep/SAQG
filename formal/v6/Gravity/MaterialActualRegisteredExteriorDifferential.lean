import Gravity.MaterialActualNativeExpressionRegular

/-! Original §9 differential route in one theorem: actual spacetime
coordinate extension, true computed cofactor/decode, physical P/Q
axial compensation, same X/ψ paths and simultaneous exterior fields.
This is a local-on-the-collar smooth differential result, not a
nonlinear tame submersion theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Matrix Set Filter
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

theorem original_actual_registered_collar_exterior_differential
    (p : ChartParameters) (N : MovingInput→Fin 9→Tangent)
    (ψ Φ : Spacetime→Spacetime) (h E : MovingInput→MaterialSmallMatrix)
    (m Em χ η ζ : MovingInput→ℝ) (O : Set MovingInput) :
    let d := originalMaterialSpacetimeDirections
    let e := originalMaterialSpacetimeDual
    let dy := d 3
    let ψ₀ := actualAxialSpacetimeExtension ψ
    let Φ₀ := actualAxialSpacetimeExtension Φ
    let H := actualMaterialTensorPullback Φ₀ d e h
    let V := nativeComputedMetricOffset p d N H
    let w := fun x=>m x-nativeMaterialMarkResponse p dy V x
    let ξ := actualNativeCoordinateAxial p d dy 0 2 w
    let W := fun x=>V x+materialAxialVelocity d ξ x
    let Xdot := fun x=>η x • W x
    let axialDot := fun x=>ζ x • ξ x
    IsOpen O →
    (∀ q∈tsupport χ,q∈O ∧ ψ₀ q∈O) →
    (∀ q∈tsupport χ,DifferentiableAt ℝ ψ q.1 ∧ (Φ ∘ ψ =ᶠ[𝓝 q.1] id)) →
    (∀ x∈O,ContDiffAt ℝ ∞ Φ x.1) →
    (∀ x∈O,OriginalNativeAxialCollarData p d N x) →
    (∀ x∈O,MaterialSmoothRows h (Φ₀ x)) →
    (∀ x∈O,∀ i j,h (Φ₀ x) i j=h (Φ₀ x) j i) →
    (∀ x∈O,ContDiffAt ℝ ∞ m x) →
    (∀ x∈O,ContDiffAt ℝ ∞ (movingActualMark p) (x,dy)) →
    (∀ x∈O,actualTameNativeAxialDet p (fun y=>(y,dy)) dy (fun _=>d 0) (fun _=>d 2) x≠0) →
    (∀ q∈tsupport χ,η=ᶠ[𝓝 q](fun _=>1)) →
    (∀ q∈tsupport χ,η=ᶠ[𝓝 (ψ₀ q)](fun _=>1)) →
    (∀ q∈tsupport χ,ζ=ᶠ[𝓝 (ψ₀ q)](fun _=>1)) →
    (∀ q i j,HasDerivAt (fun t=>nativeMaterialExteriorMetric p d e ψ₀ Xdot axialDot χ E h t q i j) (h q i j) 0) ∧
    (∀ q,HasDerivAt (fun t=>nativeMaterialExteriorMark p dy Xdot χ Em m t q) (m q) 0) ∧
    (∀ q,HasDerivAt (fun t=>(materialAxialRetreat d axialDot t ∘ ψ₀) q)
      (-materialAxialVelocity d axialDot (ψ₀ q)) 0) ∧
    tsupport Xdot⊆tsupport η ∧ tsupport axialDot⊆tsupport ζ := by
  intro d e dy ψ₀ Φ₀ H V w ξ W Xdot axialDot hO collar coord phi D hs hSym mS mJ rank cut1 cut2 cut3
  have F (x : MovingInput) (hx : x∈O) : ContDiffAt ℝ ∞ Φ₀ x :=
    ((phi x hx).comp x contDiffAt_fst).prodMk contDiffAt_snd
  have S (x : MovingInput) (hx : x∈O) : MaterialSmoothRows H x :=
    original_actual_material_pullback_smooth_at Φ₀ d e h x (F x hx) (hs x hx)
  exact original_actual_computed_spacetime_collar_exterior_right_inverse p N ψ Φ h E m Em χ η ζ O
    hO collar coord phi D hs hSym
    (original_actual_computed_native_offset_regular_on p d N H hO D S)
    mS mJ rank cut1 cut2 cut3

#print axioms original_actual_registered_collar_exterior_differential
end SAQG.Sections.Gravity.MaterialGramConnection
