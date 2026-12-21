import Dynamics.DressedSignedSpectrum

/-! Exact opposite-sign pairing of the actual signed scalar block.
Conjugation identities use the full real finite matrices, so degeneracy
inside either sign cannot affect the proof. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def signedCopyQuarterTurn : Matrix (Fin 2) (Fin 2) ℝ := !![0,-1;1,0]

def signedBodyQuarterTurn (ι : Type*) [DecidableEq ι] :
    Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ :=
  (1:Matrix ι ι ℝ) ⊗ₖ signedCopyQuarterTurn

theorem signedCopyQuarterTurn_transpose : signedCopyQuarterTurnᵀ=-signedCopyQuarterTurn := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [signedCopyQuarterTurn]

theorem signedCopyQuarterTurn_orthogonal : signedCopyQuarterTurnᵀ*signedCopyQuarterTurn=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [signedCopyQuarterTurn,Matrix.mul_apply,Fin.sum_univ_two]

private theorem signedBodyQuarterTurn_transpose_kronecker :
    (signedBodyQuarterTurn ι)ᵀ=(1:Matrix ι ι ℝ) ⊗ₖ signedCopyQuarterTurnᵀ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [signedBodyQuarterTurn,Matrix.transpose_apply,Matrix.kronecker_apply,Matrix.one_apply,eq_comm]

theorem signedBodyQuarterTurn_transpose : (signedBodyQuarterTurn ι)ᵀ=-signedBodyQuarterTurn ι := by
  rw [signedBodyQuarterTurn_transpose_kronecker,signedCopyQuarterTurn_transpose]
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [signedBodyQuarterTurn,Matrix.kronecker_apply]

theorem signedBodyQuarterTurn_orthogonal : (signedBodyQuarterTurn ι)ᵀ*signedBodyQuarterTurn ι=1 := by
  rw [signedBodyQuarterTurn_transpose_kronecker,signedBodyQuarterTurn,←Matrix.mul_kronecker_mul,
    Matrix.one_mul,signedCopyQuarterTurn_orthogonal,Matrix.one_kronecker_one]

theorem signedBodyQuarterTurn_action (v : SignedBlockIndex ι→ℝ) :
    signedBodyQuarterTurn ι *ᵥ v=signedPairQuarterTurn v := by
  funext q
  rcases q with ⟨i,a⟩
  rw [Matrix.mulVec_apply,dotProduct,Fintype.sum_prod_type]
  simp only [Matrix.row_apply,signedBodyQuarterTurn,Matrix.kronecker_apply,Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · fin_cases a <;> simp [Fin.sum_univ_two,signedCopyQuarterTurn,signedPairQuarterTurn]
  · intro j _ hj
    simp [Ne.symm hj,hj]
  · simp

theorem actual_body_quarterturn_anticommutes (S : SpectralPort ι) (r : ℝ) :
    realSignedScalarBody S r*signedBodyQuarterTurn ι=
      -(signedBodyQuarterTurn ι*realSignedScalarBody S r) := by
  ext i j
  have H := actual_signed_body_anticommutes_turn S r (Pi.single j 1)
  rw [←signedBodyQuarterTurn_action,←signedBodyQuarterTurn_action,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec] at H
  have h := congrFun H i
  simpa only [Matrix.mulVec_single_one,Pi.neg_apply,Matrix.neg_apply,Matrix.col_apply] using h

theorem dressed_copy_quarterturn_mounted (S : SpectralPort ι) :
    signedBodyQuarterTurn ι*dressedScalarIncident S=dressedScalarIncident S*signedCopyQuarterTurn := by
  ext ⟨i,a⟩ b
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,signedBodyQuarterTurn,Matrix.kronecker_apply,
    Matrix.one_apply,dressedScalarIncident]
  rw [Finset.sum_eq_single i]
  · fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two,signedCopyQuarterTurn,mul_comm]
  · intro j _ hj
    simp [hj,Ne.symm hj]
  · simp

theorem dressedSignedSpec_positive_of_all (S : SpectralPort ι) (r : ℝ) (f : ℝ→ℝ)
    (h : ∀ j, 0<f (dressedSignedEigen S r j)) : (dressedSignedSpec S r f).PosDef := by
  let U := dressedSignedEigenframe S r
  have hu : Function.Injective Uᵀ.mulVec := by
    intro x y hxy
    have he := congrArg (fun v => U *ᵥ v) hxy
    simpa only [Matrix.mulVec_mulVec,dressedSignedEigenframe_right S r,Matrix.one_mulVec,U] using he
  have hd : (diagonal (fun j => f (dressedSignedEigen S r j))).PosDef :=
    Matrix.posDef_diagonal_iff.2 h
  simpa [dressedSignedSpec,U,Matrix.conjTranspose_transpose] using
    hd.conjTranspose_mul_mul_same hu

theorem actual_dressed_magnitude_positive (S : SpectralPort ι) (r : ℝ) :
    (dressedBodyMagnitude S r).PosDef := by
  apply dressedSignedSpec_positive_of_all
  exact fun j => abs_pos.2 (actual_real_signed_body_eigen_ne S r j)

theorem actual_dressed_gram_root_positive (S : SpectralPort ι) (r : ℝ) :
    (dressedBodyGramRoot S r).PosDef := by
  apply dressedSignedSpec_positive_of_all
  exact fun j => Real.sqrt_pos.2 (dressedFluxScale_positive S
    (abs_pos.2 (actual_real_signed_body_eigen_ne S r j)))

/-- Conjugate by the actual orthogonal signed-pair rotation, here only as
an exact matrix expression rather than a change in the physical port. -/
def signedPairConjugate (A : Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ) :=
  (signedBodyQuarterTurn ι)ᵀ*A*signedBodyQuarterTurn ι

theorem signedPairConjugate_mul (A B : Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ) :
    signedPairConjugate (A*B)=signedPairConjugate A*signedPairConjugate B := by
  let J := signedBodyQuarterTurn ι
  have H : J*Jᵀ=1 := mul_eq_one_comm.mp signedBodyQuarterTurn_orthogonal
  change Jᵀ*(A*B)*J=(Jᵀ*A*J)*(Jᵀ*B*J)
  calc
    _ = Jᵀ*A*(J*Jᵀ)*B*J := by rw [H,Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem signedPairConjugate_body (S : SpectralPort ι) (r : ℝ) :
    signedPairConjugate (realSignedScalarBody S r)= -realSignedScalarBody S r := by
  rw [signedPairConjugate,Matrix.mul_assoc,actual_body_quarterturn_anticommutes,
    Matrix.mul_neg,←Matrix.mul_assoc,signedBodyQuarterTurn_orthogonal,Matrix.one_mul]

theorem signedPairConjugate_magnitude (S : SpectralPort ι) (r : ℝ) :
    signedPairConjugate (dressedBodyMagnitude S r)=dressedBodyMagnitude S r := by
  let B := dressedBodyMagnitude S r
  let J := signedBodyQuarterTurn ι
  have hB : B.PosDef := actual_dressed_magnitude_positive S r
  have hj : Function.Injective J.mulVec := by
    intro x y hxy
    have he := congrArg (fun v => Jᵀ *ᵥ v) hxy
    simpa only [Matrix.mulVec_mulVec,signedBodyQuarterTurn_orthogonal,Matrix.one_mulVec,J] using he
  have hC : (signedPairConjugate B).PosDef := by
    simpa [signedPairConjugate,J] using hB.conjTranspose_mul_mul_same hj
  let D := realSignedScalarBody S r
  have hBD : B*B=D*D := actual_dressed_magnitude_square S r
  have hSq : (signedPairConjugate B)^2=B^2 := by
    calc
      _ = signedPairConjugate (B*B) := by rw [pow_two,signedPairConjugate_mul]
      _ = signedPairConjugate (D*D) := by rw [hBD]
      _ = signedPairConjugate D*signedPairConjugate D := signedPairConjugate_mul _ _
      _ = B^2 := by
        rw [show signedPairConjugate D=-D from signedPairConjugate_body S r,
          neg_mul_neg,pow_two,hBD]
  calc
    signedPairConjugate B = CFC.sqrt ((signedPairConjugate B)^2) :=
      (CFC.sqrt_sq _ hC.posSemidef.nonneg).symm
    _ = CFC.sqrt (B^2) := by rw [hSq]
    _ = B := CFC.sqrt_sq B hB.posSemidef.nonneg

theorem signedPairConjugate_sign (S : SpectralPort ι) (r : ℝ) :
    signedPairConjugate (dressedBodySign S r)= -dressedBodySign S r := by
  let B := dressedBodyMagnitude S r
  let Q := dressedBodySign S r
  have hB : B.PosDef := actual_dressed_magnitude_positive S r
  have hi := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)
  let D := realSignedScalarBody S r
  have hQB : Q*B=D := actual_dressed_sign_magnitude S r
  have H : signedPairConjugate Q*B = (-Q)*B := by
    calc
      _ = signedPairConjugate Q*signedPairConjugate B := by
        rw [show signedPairConjugate B=B from signedPairConjugate_magnitude S r]
      _ = signedPairConjugate (Q*B) := (signedPairConjugate_mul _ _).symm
      _ = -D := by rw [hQB]; exact signedPairConjugate_body S r
      _ = (-Q)*B := by rw [Matrix.neg_mul,hQB]
  have H' := congrArg (fun A => A*B⁻¹) H
  simpa only [Matrix.mul_assoc,hi,Matrix.mul_one] using H'

#print axioms actual_body_quarterturn_anticommutes
#print axioms dressed_copy_quarterturn_mounted
#print axioms signedPairConjugate_magnitude
#print axioms signedPairConjugate_sign
end SAQG.Full.Dynamics
