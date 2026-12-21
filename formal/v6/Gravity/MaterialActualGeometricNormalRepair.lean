import Gravity.MaterialActualMissingNormal
import Gravity.MaterialActualDensityContraction

/-! Literal geometric reconstruction of a §9 material linear test using the
exact real normal matrix, not a postulated whole-metric linear inverse. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 384
open Matrix Set Filter
open scoped BigOperators Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local irreducible] Matrix.det actualMaterialNormalTest actualMaterialNineNormalMatrix

def actualMaterialGeometricNormalCorrection (κ : ℝ) (F : H→Laboratory) (U Uinv : H→M3)
    (d : Fin 4→H) (N : H→Fin 9→Tangent) (ξ : H→Fin 4→ℝ)
    (h : H→MaterialSmallMatrix) (q : H) : Tangent :=
  actualMaterialNormalTest κ F U Uinv q d (N q) (fun i=>
    h q (materialNineMetricPair i).1 (materialNineMetricPair i).2-
    materialTangentMetricVariation κ F U Uinv d ξ
      (materialNineMetricPair i).1 (materialNineMetricPair i).2 q)

def actualMaterialGeometricDisplacement (κ : ℝ) (F : H→Laboratory) (U Uinv : H→M3)
    (d : Fin 4→H) (N : H→Fin 9→Tangent) (ξ : H→Fin 4→ℝ)
    (h : H→MaterialSmallMatrix) (q : H) : Tangent :=
  (∑ i,ξ q i • targetVelocity F U Uinv (d i) q) +
    actualMaterialGeometricNormalCorrection κ F U Uinv d N ξ h q

theorem original_actual_material_normal_repair_germ
    (κ : ℝ) {F : H→Laboratory} {U Uinv : H→M3} {q : H}
    (d : Fin 4→H) (N : H→Fin 9→Tangent) (ξ : H→Fin 4→ℝ) (h : H→MaterialSmallMatrix)
    (normal : ∀ᶠ x in 𝓝 q,∀ a i,targetPair κ (N x a) (targetVelocity F U Uinv (d i) x)=0)
    (rank : ∀ᶠ x in 𝓝 q,(actualMaterialNineNormalMatrix κ F U Uinv x d (N x)).det≠0) :
 ∀ᶠ x in 𝓝 q,(∀ i,targetPair κ (actualMaterialGeometricNormalCorrection κ F U Uinv d N ξ h x) (targetVelocity F U Uinv (d i) x)=0) ∧
      ∀ i,-2*targetPair κ (actualMaterialGeometricNormalCorrection κ F U Uinv d N ξ h x) (secondForm F U Uinv
        (d (materialNineMetricPair i).1) (d (materialNineMetricPair i).2) x) =
        h x (materialNineMetricPair i).1 (materialNineMetricPair i).2-
        materialTangentMetricVariation κ F U Uinv d ξ
          (materialNineMetricPair i).1 (materialNineMetricPair i).2 x := by
    filter_upwards [normal,rank] with x n rk
    let r : Fin 9→ℝ := fun i=>
      h x (materialNineMetricPair i).1 (materialNineMetricPair i).2-
      materialTangentMetricVariation κ F U Uinv d ξ
        (materialNineMetricPair i).1 (materialNineMetricPair i).2 x
    have L : (actualMaterialGeometricNormalCorrection κ F U Uinv d N ξ h x)=actualMaterialNormalTest κ F U Uinv x d (N x) r := rfl
    rw [L]
    exact original_actual_normal_nine_residual_rows κ F U Uinv x d (N x) r n rk

#print axioms original_actual_material_normal_repair_germ
end SAQG.Sections.Gravity.MaterialGramConnection
