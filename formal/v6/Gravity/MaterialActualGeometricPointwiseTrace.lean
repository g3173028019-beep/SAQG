import Gravity.MaterialActualGeometricTestReadback
import Gravity.MaterialActualTensorAssembly

/-! True pointwise finite C trace of the full local geometric test,
with opaque scalar summation, no conversion through matrix extensionality
on any material field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 340000
open Filter Set
open scoped Topology BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

private theorem opaque_trace_lemma
    (κ : ℝ) (C : ChartFourTensor) (Y : Tangent)
    (B : Fin 4→Fin 4→Tangent) (X : Fin 4→Tangent) (w : Fin 4→ℝ)
    (D T : Fin 4→Fin 4→ℝ) (read : ∀ i j,D i j=T i j-2*targetPair κ Y (B i j))
    (kernel : (∑ i,∑ j,C i j • B i j)=∑ i,w i • X i)
    (hN : ∀ i,targetPair κ Y (X i)=0) :
    (∑ i,∑ j,C i j*D i j)=∑ i,∑ j,C i j*T i j := by
  let N := actualMaterialNormalResponseAt κ Y B
  have Z : materialDensityPair C N=0 := actual_material_annihilate_normal_response κ C Y B X w kernel hN
  change (∑ i,∑ j,C i j*(-2*targetPair κ Y (B i j)))=0 at Z
  have e (i j : Fin 4) :
      C i j*D i j=C i j*T i j+C i j*(-2*targetPair κ Y (B i j)) := by
    rw [read i j]
    ring
  simp_rw [e,Finset.sum_add_distrib,Z,add_zero]

private theorem opaque_symm_lemma {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (V : H→Tangent) (u v q : H) :
    materialMetricVariation κ F U Ui V u v q=materialMetricVariation κ F U Ui V v u q := by
  let A := targetVelocity F U Ui u q
  let B := targetVelocity F U Ui v q
  let a := covariant U Ui V u q
  let b := covariant U Ui V v q
  change targetPair κ a B+targetPair κ A b=targetPair κ b A+targetPair κ B a
  calc
    _=targetPair κ A b+targetPair κ a B := add_comm _ _
    _=_ := congrArg₂ (fun x y : ℝ=>x+y) (targetPair_symm κ A b) (targetPair_symm κ a B)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_geometric_pointwise_symmetric
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (ξ : H→Fin 4→ℝ) (h : H→MaterialSmallMatrix) (q : H) (i j : Fin 4) :
    materialMetricVariation κ F U Ui (actualMaterialGeometricDisplacement κ F U Ui d N ξ h)
      (d i) (d j) q =
    materialMetricVariation κ F U Ui (actualMaterialGeometricDisplacement κ F U Ui d N ξ h)
      (d j) (d i) q :=
  opaque_symm_lemma κ F U Ui (actualMaterialGeometricDisplacement κ F U Ui d N ξ h) (d i) (d j) q

theorem original_actual_geometric_pointwise_C_trace
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hf : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (ξ : H→Fin 4→ℝ) (C : MaterialSmallMatrix) (h : H→MaterialSmallMatrix)
    (hV : DifferentiableMaterialTest (actualMaterialGeometricDisplacement κ F U Ui d N ξ h) q)
    (normal : ∀ᶠ x in 𝓝 q,∀ a i,targetPair κ (N x a) (targetVelocity F U Ui (d i) x)=0)
    (rank : ∀ᶠ x in 𝓝 q,(actualMaterialNineNormalMatrix κ F U Ui x d (N x)).det≠0)
    (a : Fin 4→ℝ)
    (kernel : (∑ i,∑ j,C i j • secondForm F U Ui (d i) (d j) q) =
      ∑ i,a i • targetVelocity F U Ui (d i) q) :
    (∑ i,∑ j,C i j*materialMetricVariation κ F U Ui
      (actualMaterialGeometricDisplacement κ F U Ui d N ξ h) (d i) (d j) q) =
    ∑ i,∑ j,C i j*materialTangentMetricVariation κ F U Ui d ξ i j q :=
  opaque_trace_lemma κ C (actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h q)
    (fun i j=>secondForm F U Ui (d i) (d j) q) (fun i=>targetVelocity F U Ui (d i) q) a
    (fun i j=>materialMetricVariation κ F U Ui
      (actualMaterialGeometricDisplacement κ F U Ui d N ξ h) (d i) (d j) q)
    (fun i j=>materialTangentMetricVariation κ F U Ui d ξ i j q)
    (original_actual_geometric_test_readback κ hf d N ξ h hV normal rank)
    kernel (original_actual_material_normal_repair_germ κ d N ξ h normal rank).self_of_nhds.1

#print axioms original_actual_geometric_pointwise_symmetric
#print axioms original_actual_geometric_pointwise_C_trace
end SAQG.Sections.Gravity.MaterialGramConnection
