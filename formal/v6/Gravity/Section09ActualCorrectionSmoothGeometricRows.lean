import Gravity.Section09RootNineMetric
import Gravity.Section09RootComputedTrace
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

private theorem smooth_plain_tenth_rows (C : MaterialSmallMatrix)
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

theorem original_smooth_correction_all_ten_of_normal_contraction
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H} (d : Fin 4→H)
    (hF : MaterialSmoothFieldAt F U Ui q)
    (sB : ∀ i j,secondForm F U Ui (d i) (d j) q=secondForm F U Ui (d j) (d i) q)
    (N : H→Fin 9→Tangent) (h : H→MaterialSmallMatrix) (ξ : H→Fin 4→ℝ)
    (normal : ∀ᶠ x in 𝓝 q,∀ a i,targetPair κ (N x a) (targetVelocity F U Ui (d i) x)=0)
    (rank : ∀ᶠ x in 𝓝 q,(actualMaterialNineNormalMatrix κ F U Ui x d (N x)).det≠0)
    (hsym : ∀ i j,h q i j=h q j i)
    (hV : DifferentiableMaterialTest (actualMaterialGeometricDisplacement κ F U Ui d N ξ h) q)
    (C : MaterialSmallMatrix) (Z : C 0 0=1)
    (z : (∑ i,∑ j,C i j*((-2)*targetPair κ
      (actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h q)
      (secondForm F U Ui (d i) (d j) q)))=0) :
    (∑ i,∑ j,C i j*materialTangentMetricVariation κ F U Ui d ξ i j q)=
        ∑ i,∑ j,C i j*h q i j →
    ∀ i j,materialMetricVariation κ F U Ui
      (actualMaterialGeometricDisplacement κ F U Ui d N ξ h) (d i) (d j) q=h q i j := by
  intro trace
  let Y := actualMaterialGeometricDisplacement κ F U Ui d N ξ h
  let D : Fin 4→Fin 4→ℝ := fun i j=>materialMetricVariation κ F U Ui Y (d i) (d j) q
  have tr0 : (∑ i,∑ j,C i j*D i j)=
      ∑ i,∑ j,C i j*materialTangentMetricVariation κ F U Ui d ξ i j q :=
    original_smooth_correction_trace_from_normal_contraction κ (F:=F) (U:=U) (Ui:=Ui) (q:=q)
      d hF sB N h ξ normal rank hV C z
  have tr : (∑ i,∑ j,C i j*D i j)=∑ i,∑ j,C i j*h q i j := tr0.trans trace
  have sy (i j : Fin 4) : D i j=D j i :=
    original_actual_geometric_pointwise_symmetric κ F U Ui d N ξ h q i j
  have ni (i : Fin 9) : D (materialNineMetricPair i).1 (materialNineMetricPair i).2 =
      h q (materialNineMetricPair i).1 (materialNineMetricPair i).2 :=
    original_smooth_geometric_nine_metric_rows κ (F:=F) (U:=U) (Ui:=Ui) (q:=q)
      d hF sB N ξ h hV normal rank i
  change ∀ i j,D i j=h q i j
  exact smooth_plain_tenth_rows C D (h q) Z sy hsym ni tr

#print axioms original_smooth_correction_all_ten_of_normal_contraction
end SAQG.Sections.Gravity.MaterialGramConnection
