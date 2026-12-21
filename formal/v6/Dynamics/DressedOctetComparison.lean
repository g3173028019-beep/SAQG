import Dynamics.DressedComparisonSolves
import Dynamics.DressedOctetOperator

/-! Actual ordered-pair algebra without an externally supplied body basis.
The left support is still the registered H,e in its measured mass frame.
The receiving B is the genuine current signed-octet magnitude. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 1500000
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def dressedComparisonReceive (S : SpectralPort ι) (B : Matrix κ κ ℝ) (i : ι) :
    Matrix κ κ ℝ := B*(B+S.mass i • (1:Matrix κ κ ℝ))⁻¹

def completeOrderedComparison (S : SpectralPort ι) (B : Matrix κ κ ℝ) :
    Matrix (ι×κ) κ ℝ :=
  fun iu v => S.column iu.1*dressedComparisonReceive S B iu.1 iu.2 v

theorem dressedComparisonReceive_correct (S : SpectralPort ι) (B : Matrix κ κ ℝ)
    (hB : B.PosDef) (i : ι) :
    (B+S.mass i • (1:Matrix κ κ ℝ))*dressedComparisonReceive S B i=B := by
  let A := B+S.mass i • (1:Matrix κ κ ℝ)
  have hA : A.PosDef := hB.add_posSemidef (Matrix.PosSemidef.one.smul (S.positive i).le)
  have hc : A*B=B*A := by
    simp [A,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
  change A*(B*A⁻¹)=B
  rw [←Matrix.mul_assoc,hc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),Matrix.mul_one]

private theorem loaded_impedance_entry (S : SpectralPort ι) (B : Matrix κ κ ℝ)
    (i j : ι) (u v : κ) :
    loadedPairImpedance (diagonal S.mass) B (i,u) (j,v)=
      if i=j then (B+S.mass i • (1:Matrix κ κ ℝ)) u v else 0 := by
  by_cases h : i=j <;>
    simp [loadedPairImpedance,Matrix.kronecker_apply,Matrix.diagonal_apply,Matrix.one_apply,
      Matrix.smul_apply,h,add_comm]

theorem actual_nondiagonal_ordered_comparison (S : SpectralPort ι) (B : Matrix κ κ ℝ)
    (hB : B.PosDef) :
    loadedPairImpedance (diagonal S.mass) B*completeOrderedComparison S B=
      ((1:Matrix ι ι ℝ) ⊗ₖ B)*(loadedPairIncident (κ:=κ) S) := by
  ext ⟨i,u⟩ v
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [loaded_impedance_entry,completeOrderedComparison,Matrix.kronecker_apply,
    Matrix.one_apply,loadedPairIncident]
  rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
  · simp only [ite_true,one_mul]
    have h := congrArg (fun A : Matrix κ κ ℝ => A u v) (dressedComparisonReceive_correct S B hB i)
    rw [Matrix.mul_apply] at h
    have h₁ : (∑ w, (B+S.mass i • (1:Matrix κ κ ℝ)) u w *
          (S.column i*dressedComparisonReceive S B i w v)) =
          S.column i*B u v := by
      rw [←h,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
    rw [h₁,Finset.sum_eq_single v]
    · simp [mul_comm]
    · intro w _ hw
      simp [hw]
    · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem actual_ordered_comparison_gram (S : SpectralPort ι) (B : Matrix κ κ ℝ) :
    (2:ℝ) • ((loadedPairIncident (κ:=κ) S)ᵀ*completeOrderedComparison S B)=
      (2:ℝ) • (B*(∑ i, S.p i • (B+S.mass i • (1:Matrix κ κ ℝ))⁻¹)) := by
  have h : B*(∑ i, S.p i • (B+S.mass i • (1:Matrix κ κ ℝ))⁻¹)=
      ∑ i, S.p i • dressedComparisonReceive S B i := by
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_smul] <;> rfl
  rw [h]
  ext u v
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.transpose_apply,loadedPairIncident,completeOrderedComparison,Matrix.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single u]
  · simp only [ite_true,Matrix.smul_apply,smul_eq_mul,SpectralPort.p]
    ring
  · intro w _ hw
    simp [hw]
  · simp

theorem actual_octet_all_literal_control_equations (S : SpectralPort ι) (x a b : ℝ) :
    let D := tensorMass (diagonal S.mass) S.column x a b
    let B := actualDressedOctetMagnitude S x a b
    let Q := actualDressedOctetSign S x a b
    let R := actualDressedOctetGramRoot S x a b
    let V := actualDressedOctetPort S x a b
    let X := completeOrderedComparison S B
    DressedControlEquations (diagonal S.mass) D (loadedPairIncident S)
      (contactEmbed S.column) G0 ⟨B,Q,X,R,V⟩ := by
  intro D B Q R V X
  obtain ⟨hB,hBB,hQB,hR,hRR⟩ := actual_dressed_octet_positive_controls S x a b
  refine ⟨hB,hR,hBB,hQB,actual_nondiagonal_ordered_comparison S B hB,?_,?_⟩
  · change R*R=(2:ℝ) • ((loadedPairIncident S)ᵀ*completeOrderedComparison S B)
    rw [actual_ordered_comparison_gram]
    exact hRR
  · change (2:ℝ) • V=R*(contactEmbed S.column+Q*contactEmbed S.column*G0)
    simp only [V,actualDressedOctetPort,sameSignInput,Matrix.mul_smul,smul_smul]
    norm_num [R,Q]

#print axioms actual_nondiagonal_ordered_comparison
#print axioms actual_ordered_comparison_gram
#print axioms actual_octet_all_literal_control_equations
end SAQG.Full.Dynamics
