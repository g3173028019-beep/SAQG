import Gravity.MaterialActualGeometricTestReadback

/-! Six spatial and three time--space responses of the actual full
geometric material displacement are exactly their prescribed entries. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Filter Set
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_geometric_nine_metric_rows
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hf : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (ξ : H→Fin 4→ℝ) (h : H→MaterialSmallMatrix)
    (hV : DifferentiableMaterialTest (actualMaterialGeometricDisplacement κ F U Ui d N ξ h) q)
    (normal : ∀ᶠ x in 𝓝 q,∀ a i,targetPair κ (N x a) (targetVelocity F U Ui (d i) x)=0)
    (rank : ∀ᶠ x in 𝓝 q,(actualMaterialNineNormalMatrix κ F U Ui x d (N x)).det≠0)
    (r : Fin 9) :
    materialMetricVariation κ F U Ui (actualMaterialGeometricDisplacement κ F U Ui d N ξ h)
      (d (materialNineMetricPair r).1) (d (materialNineMetricPair r).2) q =
      h q (materialNineMetricPair r).1 (materialNineMetricPair r).2 := by
  let i := (materialNineMetricPair r).1
  let j := (materialNineMetricPair r).2
  let Y := actualMaterialGeometricDisplacement κ F U Ui d N ξ h
  let T := materialTangentMetricVariation κ F U Ui d ξ i j q
  let b := targetPair κ (actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h q)
    (secondForm F U Ui (d i) (d j) q)
  let g := h q i j
  have A : materialMetricVariation κ F U Ui Y (d i) (d j) q=T-2*b :=
    original_actual_geometric_test_readback κ hf d N ξ h hV normal rank i j
  have B : -2*b=g-T :=
    (original_actual_material_normal_repair_germ κ d N ξ h normal rank).self_of_nhds.2 r
  have C : T-2*b=g := by linarith only [B]
  exact A.trans C

#print axioms original_actual_geometric_nine_metric_rows
end SAQG.Sections.Gravity.MaterialGramConnection
