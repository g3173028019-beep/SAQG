import Gravity.MaterialActualMissingContractionChoice

/-! Exact normalized symmetric C array constructed from the same
operative nine normal rows, with half-weight on duplicate mixed
components. No claim that this actual array is invertible or has curl. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 256
open Matrix
open scoped BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def materialNineSymmetricCoefficients (w : Fin 9→ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, w 0/2, w 1/2, w 2/2;
    w 0/2, w 3, w 4/2, w 5/2;
    w 1/2, w 4/2, w 6, w 7/2;
    w 2/2, w 5/2, w 7/2, w 8]

def actualMaterialMissingWeights (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3)
    (q : H) (d : Fin 4→H) (N : Fin 9→Tangent) : Fin 9→ℝ :=
  -((fun j=>actualMaterialNormalTensor κ F U Ui q d (N j) 0 0) ᵥ*
    (actualMaterialNineNormalMatrix κ F U Ui q d N)⁻¹)

def actualMaterialMissingArray (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3)
    (q : H) (d : Fin 4→H) (N : Fin 9→Tangent) : Matrix (Fin 4) (Fin 4) ℝ :=
  materialNineSymmetricCoefficients (actualMaterialMissingWeights κ F U Ui q d N)

theorem materialNineSymmetricCoefficients_tt (w : Fin 9→ℝ) :
    materialNineSymmetricCoefficients w 0 0=1 := rfl

theorem materialNineSymmetricCoefficients_symmetric (w : Fin 9→ℝ) (i j : Fin 4) :
    materialNineSymmetricCoefficients w i j=materialNineSymmetricCoefficients w j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The sum over the actual sixteen metric slots counts each mixed
normal row twice, hence the exact 1/2 in the physical C array. -/
theorem original_actual_material_symmetric_C_readback
    (w : Fin 9→ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (S : ∀ i j,A i j=A j i) :
    (∑ i,∑ j,materialNineSymmetricCoefficients w i j*A i j)=
      A 0 0+w ⬝ᵥ materialNineExtract A := by
  have h01 := S 0 1
  have h02 := S 0 2
  have h03 := S 0 3
  have h12 := S 1 2
  have h13 := S 1 3
  have h23 := S 2 3
  simp [dotProduct,Fin.sum_univ_succ,materialNineSymmetricCoefficients,materialNineExtract,
    materialNineMetricPair,←h01,←h02,←h03,←h12,←h13,←h23]
  ring

private theorem native_normal_tt_linear
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3)
    (q : H) (d : Fin 4→H) (N : Fin 9→Tangent) (a : Fin 9→ℝ) :
    actualMaterialNormalTensor κ F U Ui q d (∑ j,a j • N j) 0 0 =
      (fun j=>actualMaterialNormalTensor κ F U Ui q d (N j) 0 0) ⬝ᵥ a := by
  let B := secondForm F U Ui (d 0) (d 0) q
  let L := targetLowering κ B
  have E : L (∑ j,a j • N j)=∑ j,a j*L (N j) := by
    simp only [map_sum,map_smul,smul_eq_mul]
  change -2*L (∑ j,a j • N j) = ∑ j,(-2*L (N j))*a j
  rw [E,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _=>by ring)

theorem original_actual_material_missing_array_identity
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3)
    (q : H) (d : Fin 4→H) (N : Fin 9→Tangent) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (S : ∀ i j,A i j=A j i) :
    (∑ i,∑ j,actualMaterialMissingArray κ F U Ui q d N i j*A i j)=
      actualMaterialMissingRowFunctional κ F U Ui q d N A := by
  unfold actualMaterialMissingArray
  rw [original_actual_material_symmetric_C_readback _ A S]
  let b := fun j=>actualMaterialNormalTensor κ F U Ui q d (N j) 0 0
  let M := actualMaterialNineNormalMatrix κ F U Ui q d N
  let r := materialNineExtract A
  change A 0 0+ (-(b ᵥ* M⁻¹)) ⬝ᵥ r =
    A 0 0-actualMaterialNormalTensor κ F U Ui q d (∑ j,(M⁻¹ *ᵥ r) j • N j) 0 0
  rw [native_normal_tt_linear, dotProduct_mulVec, neg_dotProduct, sub_eq_add_neg]

theorem original_actual_material_missing_array_tt_and_symm
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3)
    (q : H) (d : Fin 4→H) (N : Fin 9→Tangent) :
    actualMaterialMissingArray κ F U Ui q d N 0 0=1 ∧
      ∀ i j,actualMaterialMissingArray κ F U Ui q d N i j=
        actualMaterialMissingArray κ F U Ui q d N j i :=
  ⟨materialNineSymmetricCoefficients_tt _,materialNineSymmetricCoefficients_symmetric _⟩

#print axioms original_actual_material_symmetric_C_readback
#print axioms original_actual_material_missing_array_identity
#print axioms original_actual_material_missing_array_tt_and_symm
end SAQG.Sections.Gravity.MaterialGramConnection
