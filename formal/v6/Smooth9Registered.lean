import Smooth9Native
import Gravity.MaterialActualRegisteredExteriorDifferential

/-! §9. Use the actual inverse of the periodic displacement inside the
registered exterior theorem. This removes the supplied inverse germ,
its smoothness assumptions and the supplied coordinate derivative.
The collar rank conditions, support restrictions and registration remain.
The conclusion refers to the variation of the same two physical paths. -/
noncomputable section
open Function Filter UnitAddTorus Finset Set Matrix
open scoped BigOperators Topology ContDiff NNReal Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Smooth9
open SAQG.Sections.Gravity.MaterialNash SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
local notation "I" => Fin 4
local notation "T" => Torus I
local notation "X" => Plane I

theorem periodic_registered_exterior_differential
    (u : P → I → C(T,ℂ)) (su : FamilySmooth (d:=3) u)
    (lo : Small (displacement (d:=3) u)) (a : P) (c : Spacetime ≃L[ℝ] X)
    (p : ChartParameters) (N : MovingInput→Fin 9→Tangent)
    (h E : MovingInput→MaterialSmallMatrix)
    (m Em χ η ζ : MovingInput→ℝ) (O : Set MovingInput) :
    let ψ := inChart c (shiftedLift (u a))
    let Φ := inChart c (back (d:=3) u a)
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
  intro ψ Φ d e dy ψ₀ Φ₀ H V w ξ W Xdot axialDot hO collar D hs hSym mS mJ rank cut1 cut2 cut3
  obtain ⟨S,F,J,_⟩ := chart_inverse su lo a c
  exact original_actual_registered_collar_exterior_differential p N ψ Φ h E m Em χ η ζ O
    hO collar (fun _ _ => ⟨S.differentiable (by simp) _,Eventually.of_forall J⟩)
    (fun _ _ => F.contDiffAt) D hs hSym mS mJ rank cut1 cut2 cut3

end SAQG.Sections.Gravity.Smooth9
#print axioms SAQG.Sections.Gravity.Smooth9.periodic_registered_exterior_differential
