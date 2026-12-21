import Gravity.Section09RootNormalReadback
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

theorem smooth_actual_geometric_normal_trace
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H} (d : Fin 4→H)
    (sB : ∀ i j,secondForm F U Ui (d i) (d j) q=secondForm F U Ui (d j) (d i) q)
    (N : H→Fin 9→Tangent) (h : H→MaterialSmallMatrix) (ξ : H→Fin 4→ℝ)
    (rank : (actualMaterialNineNormalMatrix κ F U Ui q d (N q)).det≠0) :
    let C := actualMaterialMissingArray κ F U Ui q d (N q)
    let A := actualMaterialNormalTensor κ F U Ui q d (actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h q)
    (∑ i,∑ j,C i j*A i j)=0 := by
  intro C A
  let W := actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h q
  obtain ⟨b,Wq⟩ : ∃ b : Fin 9→ℝ,W=∑ j,b j • N q j := by
    unfold W actualMaterialGeometricNormalCorrection actualMaterialNormalTest
    exact ⟨_,rfl⟩
  exact original_smooth_computed_correction_zero_normal_trace κ F U Ui q d (N q) b W sB rank Wq

#print axioms smooth_actual_geometric_normal_trace
end SAQG.Sections.Gravity.MaterialGramConnection
