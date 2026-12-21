import Gravity.Section09ActualCorrectionSmoothMetricRows
import Gravity.MaterialActualMissingContractionArray

/-! The computed C and nine normal repair of the actual smooth
immersion meet all ten metric rows, without postulating any tangential
contracted-curvature kernel or an analytic immersion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1400
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
attribute [local irreducible] Matrix.det actualMaterialGeometricDisplacement
  actualMaterialGeometricNormalCorrection actualMaterialNormalTest actualMaterialMissingArray
  actualMaterialLocalMetricTest actualMaterialScalarLift actualMaterialXiCovariant
  actualMaterialRaisedSymbols materialMetricVariation materialTangentMetricVariation

theorem actualCorrectionTenAlgebra
    (C : MaterialSmallMatrix) (A T G h : Fin 4→Fin 4→ℝ)
    (tt : C 0 0=1) (hsym : ∀ i j,h i j=h j i) (gsym : ∀ i j,G i j=G j i)
    (split : ∀ i j,G i j=T i j+A i j)
    (nine : ∀ i,G (materialNineMetricPair i).1 (materialNineMetricPair i).2 =
      h (materialNineMetricPair i).1 (materialNineMetricPair i).2)
    (traceA : (∑ i,∑ j,C i j*A i j)=0)
    (traceT : (∑ i,∑ j,C i j*T i j)=∑ i,∑ j,C i j*h i j) :
    ∀ i j,G i j=h i j := by
  have t : (∑ i,∑ j,C i j*G i j)=∑ i,∑ j,C i j*h i j := by
    simp only [split,mul_add,Finset.sum_add_distrib,traceA,add_zero,traceT]
  have e := original_material_tenth_row_from_normalized_C C (Matrix.of G) (Matrix.of h)
    tt gsym hsym nine t
  intro i j
  exact congrFun (congrFun e i) j

theorem original_smooth_computed_correction_zero_normal_trace
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (q : H) (d : Fin 4→H)
    (N : Fin 9→Tangent) (b : Fin 9→ℝ) (V : Tangent)
    (sym : ∀ i j,secondForm F U Ui (d i) (d j) q=secondForm F U Ui (d j) (d i) q)
    (hr : (actualMaterialNineNormalMatrix κ F U Ui q d N).det≠0)
    (hV : V=∑ i,b i • N i) :
    let C := actualMaterialMissingArray κ F U Ui q d N
    let A := actualMaterialNormalTensor κ F U Ui q d V
    (∑ i,∑ j,C i j*A i j)=0 := by
  intro C A
  have SA (i j : Fin 4) : A i j=A j i := by
    change -2*targetPair κ V (secondForm F U Ui (d i) (d j) q) =
      -2*targetPair κ V (secondForm F U Ui (d j) (d i) q)
    rw [sym i j]
  have eq : (∑ i,∑ j,C i j*A i j)=actualMaterialMissingRowFunctional κ F U Ui q d N A :=
    original_actual_material_missing_array_identity κ F U Ui q d N A SA
  apply eq.trans
  unfold A
  rw [hV]
  exact original_actual_material_missing_functional_annihilates_carried_normals κ F U Ui q d N b hr

#print axioms actualCorrectionTenAlgebra
#print axioms original_smooth_computed_correction_zero_normal_trace
end SAQG.Sections.Gravity.MaterialGramConnection
