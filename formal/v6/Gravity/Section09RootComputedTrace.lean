import Gravity.Section09RootNormalTrace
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


private theorem combine_scalar_sub_trace (C : MaterialSmallMatrix) (G T B : Fin 4→Fin 4→ℝ)
    (e : ∀ i j,G i j = T i j-2*B i j)
    (z : (∑ i,∑ j,C i j*((-2)*B i j))=0) :
    (∑ i,∑ j,C i j*G i j)=∑ i,∑ j,C i j*T i j := by
  have A (i j : Fin 4) : G i j=T i j+(-2)*B i j := (e i j).trans (by ring)
  simp only [A,mul_add,Finset.sum_add_distrib,z,add_zero]

theorem original_smooth_correction_trace_from_normal_contraction
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H} (d : Fin 4→H)
    (hF : MaterialSmoothFieldAt F U Ui q)
    (sB : ∀ i j,secondForm F U Ui (d i) (d j) q=secondForm F U Ui (d j) (d i) q)
    (N : H→Fin 9→Tangent) (h : H→MaterialSmallMatrix) (ξ : H→Fin 4→ℝ)
    (normal : ∀ᶠ x in 𝓝 q,∀ a i,targetPair κ (N x a) (targetVelocity F U Ui (d i) x)=0)
    (rank : ∀ᶠ x in 𝓝 q,(actualMaterialNineNormalMatrix κ F U Ui x d (N x)).det≠0)
    (hV : DifferentiableMaterialTest (actualMaterialGeometricDisplacement κ F U Ui d N ξ h) q)
    (C : MaterialSmallMatrix)
    (Znormal : (∑ i,∑ j,C i j*((-2)*targetPair κ
      (actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h q)
      (secondForm F U Ui (d i) (d j) q)))=0) :
    (∑ i,∑ j,C i j*materialMetricVariation κ F U Ui
        (actualMaterialGeometricDisplacement κ F U Ui d N ξ h) (d i) (d j) q) =
       ∑ i,∑ j,C i j*materialTangentMetricVariation κ F U Ui d ξ i j q := by
  let V := actualMaterialGeometricDisplacement κ F U Ui d N ξ h
  let W := actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h q
  let T : Fin 4→Fin 4→ℝ := fun i j=>materialTangentMetricVariation κ F U Ui d ξ i j q
  let G : Fin 4→Fin 4→ℝ := fun i j=>materialMetricVariation κ F U Ui V (d i) (d j) q
  let B : Fin 4→Fin 4→ℝ := fun i j=>targetPair κ W (secondForm F U Ui (d i) (d j) q)
  have Z : (∑ i,∑ j,C i j*((-2)*B i j))=0 := Znormal
  have E : ∀ i j,G i j=T i j-2*B i j :=
    smooth_actual_geometric_normal_readback κ (F:=F) (U:=U) (Ui:=Ui) (q:=q) d hF sB N h ξ normal rank hV
  show (∑ i,∑ j,C i j*G i j)=∑ i,∑ j,C i j*T i j
  exact combine_scalar_sub_trace C G T B E Z

#print axioms original_smooth_correction_trace_from_normal_contraction
end SAQG.Sections.Gravity.MaterialGramConnection
