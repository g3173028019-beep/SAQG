import Gravity.MaterialActualGeometricNineReadbacks
import Gravity.MaterialActualGeometricPointwiseTrace

/-! The original ten local metric equations, using opaque exact
physical nine-row and C-trace readbacks. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 180000
open Matrix Filter Set
open scoped Topology BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem opaque_pointwise_ten_rows (C : MaterialSmallMatrix)
    (M h : Fin 4→Fin 4→ℝ) (tt : C 0 0=1)
    (sym : ∀ i j,M i j=M j i) (hs : ∀ i j,h i j=h j i)
    (nine : ∀ i,M (materialNineMetricPair i).1 (materialNineMetricPair i).2 =
      h (materialNineMetricPair i).1 (materialNineMetricPair i).2)
    (trace : (∑ i,∑ j,C i j*M i j)= ∑ i,∑ j,C i j*h i j) :
    ∀ i j,M i j=h i j := by
  have E := original_material_tenth_row_from_normalized_C C (Matrix.of M) (Matrix.of h)
    tt sym hs nine trace
  intro i j
  exact congrFun (congrFun E i) j

theorem original_actual_material_geometric_reconstruction
    (κ : ℝ) {F : H→Laboratory} {U Uinv : H→M3} {q : H}
    (hf : AnalyticFieldAt F U Uinv q) (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (ξ : H→Fin 4→ℝ) (C : MaterialSmallMatrix) (h : H→MaterialSmallMatrix)
    (field : DifferentiableMaterialTest
      (actualMaterialGeometricDisplacement κ F U Uinv d N ξ h) q)
    (normal : ∀ᶠ x in 𝓝 q,∀ a i,targetPair κ (N x a) (targetVelocity F U Uinv (d i) x)=0)
    (rank : ∀ᶠ x in 𝓝 q,(actualMaterialNineNormalMatrix κ F U Uinv x d (N x)).det≠0)
    (tt : C 0 0=1) (hs : ∀ i j,h q i j=h q j i)
    (kernel : ∃ v : Fin 4→ℝ,
      (∑ i,∑ j,C i j • secondForm F U Uinv (d i) (d j) q) =
       ∑ i,v i • targetVelocity F U Uinv (d i) q)
    (tangential : (∑ i,∑ j,C i j*materialTangentMetricVariation κ F U Uinv d ξ i j q)=
      ∑ i,∑ j,C i j*h q i j) :
    ∀ i j,materialMetricVariation κ F U Uinv
      (actualMaterialGeometricDisplacement κ F U Uinv d N ξ h) (d i) (d j) q=h q i j := by
  obtain ⟨a,ha⟩ := kernel
  exact opaque_pointwise_ten_rows C
    (fun i j=>materialMetricVariation κ F U Uinv
      (actualMaterialGeometricDisplacement κ F U Uinv d N ξ h) (d i) (d j) q)
    (h q) tt (original_actual_geometric_pointwise_symmetric κ F U Uinv d N ξ h q)
    hs (original_actual_geometric_nine_metric_rows κ hf d N ξ h field normal rank)
    ((original_actual_geometric_pointwise_C_trace κ hf d N ξ C h field normal rank a ha).trans tangential)

#print axioms original_actual_material_geometric_reconstruction
end SAQG.Sections.Gravity.MaterialGramConnection
