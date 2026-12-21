import Gravity.MaterialActualMissingNormal

/-! Opaque finite algebra of the last step in §9's ten metric tests.
No inverse matrices or varying coordinate expressions are unfolded
in this proof. The actual geometric chart will supply its entries. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Matrix
open scoped BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

abbrev ChartFourTensor := Matrix (Fin 4) (Fin 4) ℝ

def materialDensityPair (C A : ChartFourTensor) : ℝ :=
  ∑ i,∑ j,C i j*A i j

theorem materialDensityPair_add (C A B : ChartFourTensor) :
    materialDensityPair C (A+B)=materialDensityPair C A+materialDensityPair C B := by
  unfold materialDensityPair
  simp_rw [Matrix.add_apply,mul_add,Finset.sum_add_distrib]

theorem materialDensityPair_scale (C A : ChartFourTensor) (b : ℝ) :
    materialDensityPair C (b • A)=b*materialDensityPair C A := by
  unfold materialDensityPair
  have Q (i j : Fin 4) : C i j*(b • A) i j=b*(C i j*A i j) := by
    rw [Matrix.smul_apply,smul_eq_mul]
    ring
  simp_rw [Q,←Finset.mul_sum]

/-- A genuine C-orthogonal normal correction with prescribed nine
rows yields the remaining entry by Ctt normalization. The tangent
response need only give the single tested half-trace. -/
theorem actual_assemble_ten_material_tests
    (C T N h : ChartFourTensor) (tt : C 0 0=1)
    (hsum : ∀ i j,(T+N) i j=(T+N) j i) (sh : ∀ i j,h i j=h j i)
    (Ttest : materialDensityPair C T=materialDensityPair C h)
    (Ntest : materialDensityPair C N=0)
    (nine : ∀ i, N (materialNineMetricPair i).1 (materialNineMetricPair i).2 =
      h (materialNineMetricPair i).1 (materialNineMetricPair i).2 -
      T (materialNineMetricPair i).1 (materialNineMetricPair i).2) :
    T+N=h := by
  apply original_material_tenth_row_from_normalized_C C (T+N) h tt hsum sh
  · intro i
    rw [Matrix.add_apply,nine i]
    abel
  · change materialDensityPair C (T+N)=materialDensityPair C h
    rw [materialDensityPair_add,Ttest,Ntest,add_zero]

def actualMaterialNormalResponseAt (κ : ℝ) (Y : Tangent)
    (B : Fin 4→Fin 4→Tangent) : ChartFourTensor :=
  Matrix.of (fun i j=>-2*targetPair κ Y (B i j))

theorem actual_material_annihilate_normal_response
    (κ : ℝ) (C : ChartFourTensor) (Y : Tangent)
    (B : Fin 4→Fin 4→Tangent) (X : Fin 4→Tangent) (a : Fin 4→ℝ)
    (kernel : (∑ i,∑ j,C i j • B i j)=∑ i,a i • X i)
    (hN : ∀ i,targetPair κ Y (X i)=0) :
    materialDensityPair C (actualMaterialNormalResponseAt κ Y B)=0 := by
  let L := targetLowering κ Y
  have k : L (∑ i,∑ j,C i j • B i j)=0 := by
    rw [kernel,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,smul_eq_mul]
    change a i * targetPair κ (X i) Y=0
    rw [targetPair_symm κ,hN i,mul_zero]
  let A : ChartFourTensor := Matrix.of fun i j=>L (B i j)
  have r : actualMaterialNormalResponseAt κ Y B=(-2:ℝ) • A := by
    ext i j
    change -2*targetPair κ Y (B i j)= -2*targetPair κ (B i j) Y
    rw [targetPair_symm κ Y]
  have Pair : materialDensityPair C A = L (∑ i,∑ j,C i j • B i j) := by
    unfold materialDensityPair
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  rw [r,materialDensityPair_scale,Pair,k,mul_zero]

#print axioms actual_assemble_ten_material_tests
#print axioms actual_material_annihilate_normal_response
end SAQG.Sections.Gravity.MaterialGramConnection
