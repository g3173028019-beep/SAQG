import Gravity.MaterialActualMissingContractionArray

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
open Matrix
open scoped BigOperators Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

private theorem remove_normal_factor
    (C A P : Matrix (Fin 4) (Fin 4) ℝ)
    (scale : ∀ i j,A i j=(-2)*P i j)
    (zero : (∑ i,∑ j,C i j*A i j)=0) :
    (∑ i,∑ j,C i j*P i j)=0 := by
  have e (i j : Fin 4) : C i j*A i j=(-2)*(C i j*P i j) := by
    rw [scale i j]
    ring
  simp_rw [e,←Finset.mul_sum] at zero
  exact (mul_eq_zero.mp zero).resolve_left (by norm_num)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
private theorem actualNormalTensorSymm
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hf : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (V : Tangent) (i j : Fin 4) :
    actualMaterialNormalTensor κ F U Ui q d V i j =
      actualMaterialNormalTensor κ F U Ui q d V j i := by
  have H := raised_connection_torsion_free hf.lab hf.compact hf.inverse hf.inverseOn (d i) (d j)
  simp only [actualMaterialNormalTensor,Matrix.of_apply]
  exact congrArg (fun W : Tangent=>-2*targetPair κ V W) H

/-- The computed C kills the literal physical nine-normal span. The
remaining B-span modulo tangent follows once the original physical
basis/decomposition is supplied, not from target dimension by fiat. -/
theorem original_actual_material_computed_C_annihilates_normal_span
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hf : AnalyticFieldAt F U Ui q) (d : Fin 4→H)
    (N : Fin 9→Tangent) (a : Fin 9→ℝ)
    (hr : (actualMaterialNineNormalMatrix κ F U Ui q d N).det≠0) :
    (∑ i,∑ j,actualMaterialMissingArray κ F U Ui q d N i j *
        targetPair κ (∑ ℓ,a ℓ • N ℓ) (secondForm F U Ui (d i) (d j) q))=0 := by
  let B := fun i j : Fin 4=>secondForm F U Ui (d i) (d j) q
  let V := ∑ ℓ,a ℓ • N ℓ
  let A := actualMaterialNormalTensor κ F U Ui q d V
  let C := actualMaterialMissingArray κ F U Ui q d N
  have sym : ∀ i j,A i j=A j i := actualNormalTensorSymm κ hf d V
  have K : (∑ i,∑ j,C i j*A i j)=0 :=
    (original_actual_material_missing_array_identity κ F U Ui q d N A sym).trans
      (original_actual_material_missing_functional_annihilates_carried_normals κ F U Ui q d N a hr)
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i j=>targetPair κ V (B i j))
  exact remove_normal_factor C A P (fun _ _=>rfl) K

#print axioms original_actual_material_computed_C_annihilates_normal_span
end SAQG.Sections.Gravity.MaterialGramConnection
