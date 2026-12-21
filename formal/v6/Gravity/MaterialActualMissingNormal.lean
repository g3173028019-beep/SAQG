import Gravity.MaterialFullPullbackVariation

/-! The nine true mixed/spatial B rows in the §9 normal test. The
matrix is computed from actual target forms, not a prescribed response.
Nonzero determinant of these moving rows is an explicit premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix
open scoped BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def materialNineMetricPair (i : Fin 9) : Fin 4×Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)] i

def actualMaterialNineNormalMatrix (κ : ℝ) (F : H→Laboratory) (U C : H→M3)
    (q : H) (d : Fin 4→H) (N : Fin 9→Tangent) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j=>
    -2 * targetPair κ (N j) (secondForm F U C
      (d (materialNineMetricPair i).1) (d (materialNineMetricPair i).2) q)

def actualMaterialNormalTest (κ : ℝ) (F : H→Laboratory) (U C : H→M3)
    (q : H) (d : Fin 4→H) (N : Fin 9→Tangent) (r : Fin 9→ℝ) : Tangent :=
  ∑ j, (((actualMaterialNineNormalMatrix κ F U C q d N)⁻¹) *ᵥ r) j • N j

/-- Calculate the finite normal solve by the actual registered matrix.
Normality of the carried basis makes its answer normal, even if
the nine columns are not orthonormal. -/
theorem original_actual_normal_nine_residual_rows
    (κ : ℝ) (F : H→Laboratory) (U C : H→M3)
    (q : H) (d : Fin 4→H) (N : Fin 9→Tangent) (r : Fin 9→ℝ)
    (hn : ∀ j i, targetPair κ (N j) (targetVelocity F U C (d i) q)=0)
    (hdet : (actualMaterialNineNormalMatrix κ F U C q d N).det≠0) :
    let V := actualMaterialNormalTest κ F U C q d N r
    (∀ i, targetPair κ V (targetVelocity F U C (d i) q)=0) ∧
    (∀ i, -2*targetPair κ V (secondForm F U C
      (d (materialNineMetricPair i).1) (d (materialNineMetricPair i).2) q)=r i) := by
  intro V
  let M := actualMaterialNineNormalMatrix κ F U C q d N
  let a := M⁻¹ *ᵥ r
  have Vdef : V=∑ j,a j • N j := rfl
  have line (W : Tangent) : targetPair κ V W=∑ j,a j*targetPair κ (N j) W := by
    let L := targetLowering κ W
    change L V=_
    rw [Vdef,map_sum]
    simp only [map_smul,smul_eq_mul]
    rfl
  constructor
  · intro i
    rw [line]
    simp_rw [hn, mul_zero,Finset.sum_const_zero]
  · intro i
    rw [line,Finset.mul_sum]
    have h (j : Fin 9) :
        -2*(a j * targetPair κ (N j) (secondForm F U C
          (d (materialNineMetricPair i).1) (d (materialNineMetricPair i).2) q)) =
            M i j*a j := by
      dsimp [M,actualMaterialNineNormalMatrix]
      ring
    simp_rw [h]
    change (M *ᵥ a) i = _
    have H : M *ᵥ a=r := by
      change M *ᵥ (M⁻¹ *ᵥ r)=r
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),one_mulVec]
    rw [H]

/-- With the paper's Ctt normalization, equality of the genuine nine
independent entries and vanishing of the missing contraction recover
the full tensor, not just its spatial sector. -/
theorem original_material_tenth_row_from_normalized_C
    (C h h' : Matrix (Fin 4) (Fin 4) ℝ) (hC : C 0 0=1)
    (hs : ∀ i j,h i j=h j i) (hs' : ∀ i j,h' i j=h' j i)
    (rows : ∀ i, h (materialNineMetricPair i).1 (materialNineMetricPair i).2 =
      h' (materialNineMetricPair i).1 (materialNineMetricPair i).2)
    (contract : (∑ i,∑ j,C i j*h i j) = ∑ i,∑ j,C i j*h' i j) : h=h' := by
  have e (i j : Fin 4) (ne : ¬(i=0 ∧ j=0)) : h i j=h' i j := by
    fin_cases i <;> fin_cases j
    · exact (ne ⟨rfl,rfl⟩).elim
    · exact rows 0
    · exact rows 1
    · exact rows 2
    · rw [hs,hs']; exact rows 0
    · exact rows 3
    · exact rows 4
    · exact rows 5
    · rw [hs,hs']; exact rows 1
    · rw [hs,hs']; exact rows 4
    · exact rows 6
    · exact rows 7
    · rw [hs,hs']; exact rows 2
    · rw [hs,hs']; exact rows 5
    · rw [hs,hs']; exact rows 7
    · exact rows 8
  have F (i j : Fin 4) : C i j*(h i j-h' i j) =
      if i=0 ∧ j=0 then h 0 0-h' 0 0 else 0 := by
    split_ifs with p
    · rcases p with ⟨rfl,rfl⟩
      rw [hC,one_mul]
    · rw [e i j p,sub_self,mul_zero]
  have Z : (∑ i,∑ j,C i j*(h i j-h' i j))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,contract,sub_self]
  simp_rw [F] at Z
  simp [Fin.sum_univ_four] at Z
  have tt : h 0 0=h' 0 0 := sub_eq_zero.mp Z
  ext i j
  by_cases hh : i=0 ∧ j=0
  · obtain ⟨rfl,rfl⟩ := hh
    exact tt
  · exact e i j hh

#print axioms original_actual_normal_nine_residual_rows
#print axioms original_material_tenth_row_from_normalized_C
end SAQG.Sections.Gravity.MaterialGramConnection
