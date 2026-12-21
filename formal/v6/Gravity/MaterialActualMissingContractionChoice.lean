import Gravity.MaterialActualMissingNormal

/-! The missing normal contraction of §9 may be computed from the very
same nine-row physical basis, rather than assumed as independent data.
This is the normalized scalar functional before packing its symmetric
contravariant array or proving its invertibility/curl. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
open Matrix
open scoped BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def materialNineExtract (A : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 9) : ℝ :=
  A (materialNineMetricPair i).1 (materialNineMetricPair i).2

def actualMaterialNormalTensor (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3)
    (q : H) (d : Fin 4→H) (W : Tangent) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (fun i j=>-2*targetPair κ W (secondForm F U Ui (d i) (d j) q))

def actualMaterialMissingRowFunctional (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3)
    (q : H) (d : Fin 4→H) (N : Fin 9→Tangent) (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 0 0 - (actualMaterialNormalTensor κ F U Ui q d
    (actualMaterialNormalTest κ F U Ui q d N (materialNineExtract A))) 0 0

theorem original_actual_material_normal_readout_mulVec
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (q : H) (d : Fin 4→H)
    (N : Fin 9→Tangent) (a : Fin 9→ℝ) :
    materialNineExtract (actualMaterialNormalTensor κ F U Ui q d (∑ j,a j • N j)) =
      (actualMaterialNineNormalMatrix κ F U Ui q d N) *ᵥ a := by
  funext i
  let B := secondForm F U Ui (d (materialNineMetricPair i).1)
    (d (materialNineMetricPair i).2) q
  let L := targetLowering κ B
  have E : L (∑ j,a j • N j)=∑ j,a j*L (N j) := by
    simp only [map_sum,map_smul,smul_eq_mul]
  change -2*L (∑ j,a j • N j)=∑ j,(-2*L (N j))*a j
  rw [E,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _=>by ring)

theorem original_actual_material_missing_functional_annihilates_carried_normals
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (q : H) (d : Fin 4→H)
    (N : Fin 9→Tangent) (a : Fin 9→ℝ) (hr : (actualMaterialNineNormalMatrix κ F U Ui q d N).det≠0) :
    actualMaterialMissingRowFunctional κ F U Ui q d N
      (actualMaterialNormalTensor κ F U Ui q d (∑ j,a j • N j))=0 := by
  let M := actualMaterialNineNormalMatrix κ F U Ui q d N
  let V := ∑ j,a j • N j
  have E : (M⁻¹)*ᵥ(M*ᵥa)=a := by
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr),one_mulVec]
  have Y : actualMaterialNormalTest κ F U Ui q d N
      (materialNineExtract (actualMaterialNormalTensor κ F U Ui q d V))=V := by
    rw [original_actual_material_normal_readout_mulVec κ F U Ui q d N a]
    change (∑ j,((M⁻¹)*ᵥ(M*ᵥa)) j • N j)=V
    rw [E]
  change (actualMaterialNormalTensor κ F U Ui q d V) 0 0-
    (actualMaterialNormalTensor κ F U Ui q d (actualMaterialNormalTest κ F U Ui q d N
      (materialNineExtract (actualMaterialNormalTensor κ F U Ui q d V)))) 0 0=0
  exact sub_eq_zero.mpr (congrArg (fun W=> (actualMaterialNormalTensor κ F U Ui q d W) 0 0) Y.symm)

theorem original_actual_material_missing_functional_normalization
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (q : H) (d : Fin 4→H)
    (N : Fin 9→Tangent) (A : Matrix (Fin 4) (Fin 4) ℝ) (tt : A 0 0=1)
    (other : materialNineExtract A=0) :
    actualMaterialMissingRowFunctional κ F U Ui q d N A=1 := by
  have M : actualMaterialNormalTest κ F U Ui q d N (materialNineExtract A)=0 := by
    rw [other]
    simp [actualMaterialNormalTest]
  unfold actualMaterialMissingRowFunctional
  rw [tt,M]
  change 1- -2*targetPair κ 0 (secondForm F U Ui (d 0) (d 0) q)=1
  have z : targetPair κ 0 (secondForm F U Ui (d 0) (d 0) q)=0 :=
    (targetLowering κ (secondForm F U Ui (d 0) (d 0) q)).map_zero
  rw [z,mul_zero,sub_zero]

#print axioms original_actual_material_normal_readout_mulVec
#print axioms original_actual_material_missing_functional_annihilates_carried_normals
#print axioms original_actual_material_missing_functional_normalization
end SAQG.Sections.Gravity.MaterialGramConnection
