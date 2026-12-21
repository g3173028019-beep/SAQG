import Gravity.MaterialActualNativeJointSmooth
import Gravity.MaterialActualNativeJointExterior
import Gravity.MaterialActualAxialPhysicalChart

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

theorem original_actual_computed_spacetime_collar_exterior_right_inverse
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
    (∀ x∈O,ContDiffAt ℝ ∞ V x) →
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
  intro d e dy ψ₀ Φ₀ H V w ξ W Xdot axialDot hO collar coord phi D hs hSym S₀ mS mJ rank cut1 cut2 cut3
  have F (x : MovingInput) (hx : x∈O) : ContDiffAt ℝ ∞ Φ₀ x :=
    ((phi x hx).comp x contDiffAt_fst).prodMk contDiffAt_snd
  have S (x : MovingInput) (hx : x∈O) : MaterialSmoothRows H x :=
    original_actual_material_pullback_smooth_at Φ₀ d e h x (F x hx) (hs x hx)
  have sym (x : MovingInput) (hx : x∈O) (a b : Fin 4) : H x a b=H x b a :=
    original_actual_material_pullback_preserves_symmetry Φ₀ d e h x (hSym x hx) a b
  have allS (x : MovingInput) (hx : x∈O) :
      (∀ i,ContDiffAt ℝ ∞ (fun y=>ξ y i) x) ∧ ContDiffAt ℝ ∞ (materialAxialVelocity d ξ) x ∧
        ContDiffAt ℝ ∞ W x :=
    original_actual_native_axial_quantities_smooth p d dy 0 2 V m x (S₀ x hx) (mS x hx) (mJ x hx) (rank x hx)
  have cD (q : MovingInput) (hq : q∈tsupport χ) :
      DifferentiableAt ℝ ψ₀ q ∧ DifferentiableAt ℝ Φ₀ (ψ₀ q) ∧
        RespectsMaterialCoordinatePlane ψ₀ d e q ∧ (Φ₀ ∘ ψ₀ =ᶠ[𝓝 q] id) := by
    have v := coord q hq
    exact ⟨(v.1.comp q differentiableAt_fst).prodMk differentiableAt_snd,
      (F (ψ₀ q) (collar q hq).2).differentiableAt (by simp),
      original_actual_spacetime_extension_respects_chart ψ q v.1,
      original_actual_spacetime_extension_inverse_germ ψ Φ q v.2⟩
  have ξD (q : MovingInput) (hq : q∈tsupport χ) (k : Fin 4) :
      DifferentiableAt ℝ (fun x=>ξ x k) (ψ₀ q) :=
    ((allS (ψ₀ q) (collar q hq).2).1 k).differentiableAt (by simp)
  have hW (q : MovingInput) (hq : q∈tsupport χ) : ∀ᶠ x in 𝓝 (ψ₀ q),ContDiffAt ℝ ∞ W x ∧
      MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) x :=
    (show ∀ᶠ x in 𝓝 (ψ₀ q),x∈O from hO.mem_nhds (collar q hq).2).mono
      (fun x hx=>⟨(allS x hx).2.2,
        ⟨fun i=>((D x hx).physical.lab i).contDiffAt.of_le le_top,
          (D x hx).physical.compact.contDiffAt.of_le le_top,(D x hx).physical.inverse.contDiffAt.of_le le_top⟩⟩)
  have mR (q : MovingInput) (hq : q∈tsupport χ) : nativeMaterialMarkResponse p dy W q=m q := by
    let qO := (collar q hq).1
    have P := (original_actual_native_mark_covectors_smooth p dy q (mJ q qO)).1.differentiableAt (by simp)
    exact original_actual_native_joint_mark_residual p d dy 0 2 (by decide) V m q P
      ((show ∀ᶠ x in 𝓝 q,x∈O from hO.mem_nhds qO).mono (fun x hx=>rank x hx))
      ((S₀ q qO).differentiableAt (by simp)) ((allS q qO).2.1.differentiableAt (by simp))
  have hR (q : MovingInput) (hq : q∈tsupport χ) (a b : Fin 4) :
      materialMetricVariation p.κ (movingLaboratory p) (movingU p) (movingInv p)
        (nativeMaterialAmbientDirection p W) (d a) (d b) (ψ₀ q) =
      H (ψ₀ q) a b+
        actualMaterialLieMetric p.κ (movingLaboratory p) (movingU p) (movingInv p) d ξ a b (ψ₀ q) := by
    let x := ψ₀ q
    let hX := (collar q hq).2
    exact original_actual_computed_native_axial_metric_response p d N H x (D x hX) (S x hX)
      (sym x hX) ξ (ξD q hq)
      (original_actual_material_axial_tangent_differentiable p d ξ x (D x hX).physical (allS x hX).1) a b
  obtain ⟨J,M,XS,AS⟩ :=
    original_actual_native_material_exterior_joint_response p d e dy ψ₀ Φ₀ h E m Em ξ W χ η ζ
      original_material_spacetime_frame_dual cut1 cut2 cut3 cD ξD hW
      (fun q hq=>⟨((allS q (collar q hq).1).2.2).differentiableAt (by simp),
        (mJ q (collar q hq).1).differentiableAt (by simp)⟩) mR hR
  exact ⟨J,M,original_actual_material_axial_coordinate_velocity ψ₀ d axialDot,XS,AS⟩

#print axioms original_actual_computed_spacetime_collar_exterior_right_inverse
end SAQG.Sections.Gravity.MaterialGramConnection
