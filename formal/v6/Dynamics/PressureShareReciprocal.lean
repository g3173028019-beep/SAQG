import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic

/-! The proposed finite reciprocal §25 divider: the actual pressure
map is a rectangular contraction. The right and left complements
are positive CFC square roots, not fitted scalar gains. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1150000

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem blockDiag_psd (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · change (Matrix.fromBlocks A 0 0 B)ᴴ=Matrix.fromBlocks A 0 0 B
    simp only [Matrix.fromBlocks_conjTranspose,hA.isHermitian.eq,hB.isHermitian.eq,
      Matrix.conjTranspose_zero]
  · intro x
    rw [Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec,zero_add,add_zero,star_trivial]
    rw [← Sum.elim_comp_inl_inr x,sumElim_dotProduct_sumElim]
    simpa only [Function.comp_def,Sum.elim_inl,Sum.elim_inr,star_trivial] using
      add_nonneg (hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
        (hB.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

theorem pressure_other_defect_nonnegative (U : Matrix m n ℝ)
    (hU : Uᴴ * U ≤ 1) : 0 ≤ 1-U*Uᴴ := by
  letI : Invertible (1 : Matrix m m ℝ) := invertibleOne
  letI : Invertible (1 : Matrix n n ℝ) := invertibleOne
  have hR : (1-Uᴴ*U).PosSemidef := Matrix.le_iff.mp hU
  have hB : (Matrix.fromBlocks (1 : Matrix m m ℝ) U Uᴴ (1 : Matrix n n ℝ)).PosSemidef :=
    (Matrix.PosDef.fromBlocks₁₁ U 1 Matrix.PosDef.one).2 (by simpa using hR)
  apply Matrix.PosSemidef.nonneg
  simpa using (Matrix.PosDef.fromBlocks₂₂ (1 : Matrix m m ℝ) U Matrix.PosDef.one).1 hB

theorem pressure_defect_square_root_intertwines (U : Matrix m n ℝ)
    (hU : Uᴴ * U ≤ 1) :
    CFC.sqrt (1-U*Uᴴ)*U=U*CFC.sqrt (1-Uᴴ*U) := by
  let A := (1 : Matrix m m ℝ)-U*Uᴴ
  let B := (1 : Matrix n n ℝ)-Uᴴ*U
  have hA : 0≤A := pressure_other_defect_nonnegative U hU
  have hB : 0≤B := sub_nonneg.mpr hU
  let X := Matrix.fromBlocks A 0 0 B
  let Y : Matrix (m⊕n) (m⊕n) ℝ := Matrix.fromBlocks 0 U 0 0
  let Q := Matrix.fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B)
  have hQ : CFC.sqrt X=Q := by
    apply CFC.sqrt_unique
    · simp only [X,Q,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
        add_zero,zero_add,CFC.sqrt_mul_sqrt_self A hA,CFC.sqrt_mul_sqrt_self B hB]
    · exact (blockDiag_psd _ _ (CFC.sqrt_nonneg A).posSemidef (CFC.sqrt_nonneg B).posSemidef).nonneg
  have hC : Commute X Y := by
    change X*Y=Y*X
    have h : A*U=U*B := by
      dsimp [A,B]
      rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
    simp only [X,Y,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,h]
  have H : Commute (CFC.sqrt X) Y := hC.cfcₙ_nnreal NNReal.sqrt
  rw [hQ] at H
  have H' := congrArg Matrix.toBlocks₁₂ H.eq
  simpa only [Q,Y,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    Matrix.toBlocks_fromBlocks₁₂,A,B] using H'

def pressureReciprocalBlock (U : Matrix m n ℝ) : Matrix (m⊕n) (n⊕m) ℝ :=
  Matrix.fromBlocks U (CFC.sqrt (1-U*Uᴴ)) (CFC.sqrt (1-Uᴴ*U)) (-Uᴴ)

theorem pressure_reciprocal_block_unitary (U : Matrix m n ℝ) (hU : Uᴴ*U≤1) :
    (pressureReciprocalBlock U)ᴴ*pressureReciprocalBlock U=1 ∧
    pressureReciprocalBlock U*(pressureReciprocalBlock U)ᴴ=1 := by
  let P := CFC.sqrt (1-U*Uᴴ)
  let G := CFC.sqrt (1-Uᴴ*U)
  have hP : Pᴴ=P := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have hG : Gᴴ=G := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have p₂ : P*P=1-U*Uᴴ := CFC.sqrt_mul_sqrt_self _ (pressure_other_defect_nonnegative U hU)
  have g₂ : G*G=1-Uᴴ*U := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hU)
  have h₁ : P*U=U*G := pressure_defect_square_root_intertwines U hU
  have h₂ : Uᴴ*P=G*Uᴴ := by
    simpa only [Matrix.conjTranspose_mul,hP,hG] using congrArg Matrix.conjTranspose h₁
  have B : pressureReciprocalBlock U=Matrix.fromBlocks U P G (-Uᴴ) := rfl
  have B' : (pressureReciprocalBlock U)ᴴ=Matrix.fromBlocks Uᴴ G P (-U) := by
    rw [B,Matrix.fromBlocks_conjTranspose,hP,hG,Matrix.conjTranspose_neg,Matrix.conjTranspose_conjTranspose]
  constructor
  · rw [B',B,Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one]
    congr 1
    · rw [g₂]; abel
    · rw [Matrix.mul_neg,h₂,add_neg_cancel]
    · rw [Matrix.neg_mul,h₁,add_neg_cancel]
    · rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,p₂]; abel
  · rw [B',B,Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one]
    congr 1
    · rw [p₂]; abel
    · rw [Matrix.mul_neg,h₁,add_neg_cancel]
    · rw [Matrix.neg_mul,h₂,add_neg_cancel]
    · rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,g₂]; abel

theorem pressure_unique_positive_gain (W : Matrix n n ℝ) (F : ℝ) (hF : 0<F)
    (hW : W≤F • (1 : Matrix n n ℝ)) :
    let R := (1 : Matrix n n ℝ)-(F⁻¹) • W
    ∃! G : Matrix n n ℝ, 0≤G ∧ Gᴴ*G=R := by
  intro R
  have hR : 0≤R := by
    have he : R=F⁻¹ • (F • (1 : Matrix n n ℝ)-W) := by
      unfold R
      rw [smul_sub,smul_smul,inv_mul_cancel₀ hF.ne',one_smul]
    rw [he]
    exact ((Matrix.le_iff.mp hW).smul (inv_nonneg.mpr hF.le)).nonneg
  refine ⟨CFC.sqrt R,⟨CFC.sqrt_nonneg R,?_⟩,?_⟩
  · rw [(CFC.sqrt_nonneg R).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self R hR]
  · intro G hG
    rw [hG.1.posSemidef.isHermitian.eq] at hG
    exact (CFC.sqrt_unique hG.2 hG.1).symm

theorem unchanged_full_phase_path_forces_no_line (W : Matrix n n ℝ) (F : ℝ)
    (hW : 0≤W) (hBudget : W+F • (1 : Matrix n n ℝ) ≤ F • (1 : Matrix n n ℝ)) :
    W=0 := by
  apply le_antisymm _ hW
  have he : (F • (1 : Matrix n n ℝ))-(W+F • (1 : Matrix n n ℝ)) = -W := by abel
  have h := Matrix.le_iff.mp hBudget
  rw [he] at h
  apply Matrix.le_iff.mpr
  simpa only [zero_sub] using h

#print axioms pressure_other_defect_nonnegative
#print axioms pressure_defect_square_root_intertwines
#print axioms pressure_reciprocal_block_unitary
#print axioms pressure_unique_positive_gain
#print axioms unchanged_full_phase_path_forces_no_line
end SAQG.Full.Dynamics.PressureShare
