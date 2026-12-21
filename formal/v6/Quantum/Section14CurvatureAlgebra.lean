import Quantum.Section14MatrixNorm
import Quantum.Triplet

/-! Curvature contractions for the real symmetric and symmetric-unitary
sectors. The geometric derivation of these operators and of the
compact second fundamental form is in a separate module. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix
namespace SAQG.Quantum

abbrev Section14RealMatrix := Matrix Triplet Triplet ℝ

def section14Comm {K : Type*} [Ring K] (X Y : Matrix Triplet Triplet K) :
    Matrix Triplet Triplet K := X*Y-Y*X

def section14FrobSq (X : Section14RealMatrix) : ℝ :=
  ∑ i, ∑ j, (X i j)^2

theorem section14FrobSq_is_trace (X : Section14RealMatrix) :
    section14FrobSq X = (Xᵀ*X).trace := by
  unfold section14FrobSq Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,Matrix.transpose_apply,pow_two]
  exact Finset.sum_comm

theorem section14FrobSq_nonneg (X : Section14RealMatrix) : 0 ≤ section14FrobSq X :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

theorem section14FrobSq_pos (X : Section14RealMatrix) (hX : X ≠ 0) :
    0 < section14FrobSq X := by
  refine (section14FrobSq_nonneg X).lt_of_ne ?_
  intro he
  apply hX
  ext i j
  have hsum : (∑ i : Triplet, ∑ j : Triplet, X i j ^ 2) = 0 := he.symm
  have hi : (∑ j : Triplet, X i j ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => sq_nonneg (X i j)))).1 hsum i (Finset.mem_univ _)
  have hj : X i j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (X i j))).1 hi j (Finset.mem_univ _)
  have hs : X i j*X i j = 0 := by simpa only [pow_two] using hj
  exact (mul_eq_zero.mp hs).elim id id

theorem section14Comm_skew (X Y : Section14RealMatrix) (hX : Xᵀ=X) (hY : Yᵀ=Y) :
    (section14Comm X Y)ᵀ = -section14Comm X Y := by
  simp only [section14Comm,Matrix.transpose_sub,Matrix.transpose_mul,hX,hY,neg_sub]

theorem section14_doubleComm_contraction (X Y : Section14RealMatrix)
    (hX : Xᵀ=X) (hY : Yᵀ=Y) :
    (section14Comm (section14Comm X Y) Y*X).trace =
      section14FrobSq (section14Comm X Y) := by
  let C := section14Comm X Y
  change ((C*Y-Y*C)*X).trace = section14FrobSq C
  rw [section14FrobSq_is_trace,section14Comm_skew X Y hX hY]
  rw [sub_mul,Matrix.trace_sub,neg_mul,Matrix.trace_neg]
  have hR : (Y*C*X).trace = (C*(X*Y)).trace := by
    calc
      _ = (X*Y*C).trace := Matrix.trace_mul_cycle Y C X
      _ = (C*X*Y).trace := Matrix.trace_mul_cycle X Y C
      _ = _ := by rw [mul_assoc]
  have hL : (C*Y*X).trace = (C*(Y*X)).trace := by rw [mul_assoc]
  rw [hL,hR]
  have hC : C*C = C*(X*Y)-C*(Y*X) := by unfold C section14Comm; noncomm_ring
  rw [hC,Matrix.trace_sub]
  ring

noncomputable def section14CompactSecondForm (X Y : Section14RealMatrix) :
    Section14RealMatrix := (-1/2:ℝ) • (X*Y+Y*X)

private theorem trace14Cross (X Y : Section14RealMatrix) :
    ((X*Y)*(Y*X)).trace = ((X*X)*(Y*Y)).trace := by
  calc
    _ = (X*(Y*(Y*X))).trace := by rw [mul_assoc]
    _ = ((Y*(Y*X))*X).trace := Matrix.trace_mul_comm _ _
    _ = _ := by
      calc
        _ = (Y*Y*X*X).trace := by rw [← mul_assoc]
        _ = _ := by rw [mul_assoc (Y*Y) X X,Matrix.trace_mul_comm]

theorem section14_compactGauss_contraction (X Y : Section14RealMatrix)
    (hX : Xᵀ=X) (hY : Yᵀ=Y) :
    (section14CompactSecondForm X X*section14CompactSecondForm Y Y).trace -
      (section14CompactSecondForm X Y*section14CompactSecondForm X Y).trace =
      section14FrobSq (section14Comm X Y)/4 := by
  rw [section14FrobSq_is_trace,section14Comm_skew X Y hX hY]
  unfold section14CompactSecondForm section14Comm
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul,
    add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub,neg_mul,Matrix.trace_neg]
  have hBA : ((Y*X)*(X*Y)).trace = ((X*X)*(Y*Y)).trace :=
    (Matrix.trace_mul_comm (Y*X) (X*Y)).trans (trace14Cross X Y)
  have hYX : ((Y*X)*(Y*X)).trace = ((X*Y)*(X*Y)).trace := by
    calc
      _ = (Y*(X*(Y*X))).trace := by rw [mul_assoc]
      _ = ((X*(Y*X))*Y).trace := Matrix.trace_mul_comm _ _
      _ = _ := by congr 1; noncomm_ring
  simp only [hYX,hBA,trace14Cross X Y]
  ring

theorem section14_symmetricSpace_curvatureSignAlgebra (X Y : Section14RealMatrix)
    (hX : Xᵀ=X) (hY : Yᵀ=Y) :
    let Gneg := -(section14Comm (section14Comm X Y) Y*X).trace/4
    let Gpos := (section14CompactSecondForm X X*section14CompactSecondForm Y Y).trace -
      (section14CompactSecondForm X Y*section14CompactSecondForm X Y).trace
    Gneg ≤ 0 ∧ 0 ≤ Gpos ∧ (section14Comm X Y ≠ 0 → Gneg < 0 ∧ 0 < Gpos) := by
  dsimp only
  rw [section14_doubleComm_contraction X Y hX hY,section14_compactGauss_contraction X Y hX hY]
  have h := section14FrobSq_nonneg (section14Comm X Y)
  refine ⟨by linarith,by linarith,fun hnc => ?_⟩
  have h' := section14FrobSq_pos (section14Comm X Y) hnc
  constructor <;> linarith

theorem section14_noncommutingWitness :
    ∃ X Y : Section14RealMatrix, Xᵀ=X ∧ Yᵀ=Y ∧ X.trace=0 ∧ Y.trace=0 ∧ section14Comm X Y ≠ 0 := by
  let X : Section14RealMatrix := diagonal ![1,-1,0]
  let Y : Section14RealMatrix := shear 1
  refine ⟨X,Y,?_,?_,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · norm_num [X,Matrix.trace_diagonal,Fin.sum_univ_three]
  · norm_num [Y,shear,Matrix.trace_fin_three]
  · intro h
    have h0 := congrArg (fun A : Section14RealMatrix => A 0 1) h
    change ((diagonal ![(1:ℝ),-1,0]*Y-Y*diagonal ![(1:ℝ),-1,0]) 0 1) = 0 at h0
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h0
    norm_num [Y,shear] at h0

#print axioms section14_doubleComm_contraction
#print axioms section14_compactGauss_contraction
#print axioms section14_symmetricSpace_curvatureSignAlgebra
#print axioms section14_noncommutingWitness
end SAQG.Quantum
