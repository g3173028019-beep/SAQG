import Gravity.MaterialActualSmoothTangentSplit
import Gravity.MaterialActualGeometricNormalRepair

/-! One pure typed join: original explicit displacement actually
satisfies the hypotheses of the genuine smooth Gram split.
No inverse matrix is unfolded in this theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 180000
open Filter Set
open scoped Topology BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_geometric_test_readback
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hf : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (ξ : H→Fin 4→ℝ) (h : H→MaterialSmallMatrix)
    (hV : DifferentiableMaterialTest (actualMaterialGeometricDisplacement κ F U Ui d N ξ h) q)
    (normal : ∀ᶠ x in 𝓝 q,∀ a i,targetPair κ (N x a) (targetVelocity F U Ui (d i) x)=0)
    (rank : ∀ᶠ x in 𝓝 q,(actualMaterialNineNormalMatrix κ F U Ui x d (N x)).det≠0)
    (i j : Fin 4) :
    materialMetricVariation κ F U Ui (actualMaterialGeometricDisplacement κ F U Ui d N ξ h) (d i) (d j) q =
      materialTangentMetricVariation κ F U Ui d ξ i j q -
        2*targetPair κ (actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h q)
          (secondForm F U Ui (d i) (d j) q) := by
  have hN := (original_actual_material_normal_repair_germ κ d N ξ h normal rank).mono
    (fun _ t=>t.1)
  exact original_actual_material_smooth_tangent_normal_split κ hf d ξ
    (Y:=actualMaterialGeometricDisplacement κ F U Ui d N ξ h)
    (N:=actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h)
    hV (Filter.Eventually.of_forall (fun _=>rfl)) hN i j

#print axioms original_actual_geometric_test_readback
end SAQG.Sections.Gravity.MaterialGramConnection
