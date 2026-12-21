import Gravity.Section09ActualCorrectionSmoothMetricRows
import Gravity.Section09ActualCorrectionSmoothTenAlgebra

/-! The computed C and nine normal repair of the actual smooth
immersion meet all ten metric rows, without postulating any tangential
contracted-curvature kernel or an analytic immersion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 384
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
attribute [local irreducible] Matrix.det actualMaterialGeometricDisplacement
  actualMaterialGeometricNormalCorrection actualMaterialNormalTest actualMaterialMissingArray
  actualMaterialLocalMetricTest actualMaterialScalarLift actualMaterialXiCovariant
  actualMaterialRaisedSymbols materialMetricVariation materialTangentMetricVariation

theorem smooth_actual_geometric_normal_readback
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (d : Fin 4→H) (hf : MaterialSmoothFieldAt F U Ui q)
    (sB : ∀ i j,secondForm F U Ui (d i) (d j) q=secondForm F U Ui (d j) (d i) q)
    (N : H→Fin 9→Tangent)
    (h : H→MaterialSmallMatrix) (ξ : H→Fin 4→ℝ)
    (normal : ∀ᶠ x in 𝓝 q,∀ a i,targetPair κ (N x a) (targetVelocity F U Ui (d i) x)=0)
    (rank : ∀ᶠ x in 𝓝 q,(actualMaterialNineNormalMatrix κ F U Ui x d (N x)).det≠0)
    (hV : DifferentiableMaterialTest (actualMaterialGeometricDisplacement κ F U Ui d N ξ h) q)
    (i j : Fin 4) :
    materialMetricVariation κ F U Ui (actualMaterialGeometricDisplacement κ F U Ui d N ξ h) (d i) (d j) q =
      materialTangentMetricVariation κ F U Ui d ξ i j q -
        2*targetPair κ (actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h q)
          (secondForm F U Ui (d i) (d j) q) := by
  let Y : H → Tangent := actualMaterialGeometricDisplacement κ F U Ui d N ξ h
  let W : H → Tangent := actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h
  have hs : ∀ᶠ x in 𝓝 q, Y x = (∑ k, ξ x k • targetVelocity F U Ui (d k) x) + W x :=
    Filter.Eventually.of_forall fun _ => by unfold Y W actualMaterialGeometricDisplacement; rfl
  have hn : ∀ᶠ x in 𝓝 q, ∀ k, targetPair κ (W x) (targetVelocity F U Ui (d k) x) = 0 :=
    (original_actual_material_normal_repair_germ κ (F:=F) (U:=U) (Uinv:=Ui) (q:=q)
      d N ξ h normal rank).mono (fun _ z => z.1)
  exact original_smooth_correction_tangent_normal_rows κ (F:=F) (U:=U) (Ui:=Ui) (q:=q)
    d hf sB ξ (Y:=Y) (N:=W) hV hs hn i j

#print axioms smooth_actual_geometric_normal_readback
end SAQG.Sections.Gravity.MaterialGramConnection
