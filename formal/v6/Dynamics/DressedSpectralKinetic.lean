import Dynamics.DressedSignPairing

/-! The spectral Gram and its positive root are the finite original
impedance comparison as an operator on the same signed body. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dressedSignedSpec_const (S : SpectralPort ι) (r a : ℝ) :
    dressedSignedSpec S r (fun _ => a) = a • (1:Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ) := by
  let U := dressedSignedEigenframe S r
  have hD : diagonal (fun _ : SignedBlockIndex ι => a)=
      a • (1:Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,h]
  unfold dressedSignedSpec
  rw [hD,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,dressedSignedEigenframe_right]

theorem dressedSignedSpec_inv (S : SpectralPort ι) (r : ℝ) (f : ℝ→ℝ)
    (hf : ∀ t, f t≠0) :
    (dressedSignedSpec S r f)⁻¹=dressedSignedSpec S r (fun t => (f t)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [dressedSignedSpec_mul]
  have he : (fun t => f t*(f t)⁻¹)=(fun _ : ℝ => 1) := by
    funext t
    exact mul_inv_cancel₀ (hf t)
  rw [he,dressedSignedSpec_one]

private theorem dressedSignedSpec_inv_on_support (S : SpectralPort ι) (r : ℝ) (f : ℝ→ℝ)
    (hf : ∀ j, f (dressedSignedEigen S r j)≠0) :
    (dressedSignedSpec S r f)⁻¹=dressedSignedSpec S r (fun t => (f t)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [dressedSignedSpec_mul]
  unfold dressedSignedSpec
  simp only [funext fun j => mul_inv_cancel₀ (hf j),Matrix.diagonal_one,Matrix.mul_one,
    dressedSignedEigenframe_right]

private theorem dressedSignedSpec_scaled (S : SpectralPort ι) (r a : ℝ) (f : ℝ→ℝ) :
    a • dressedSignedSpec S r f=dressedSignedSpec S r (fun t => a*f t) := by
  rw [←dressedSignedSpec_mul, dressedSignedSpec_const]
  simp [Matrix.smul_mul]

private theorem dressedSignedSpec_finset {j : Type*} (s : Finset j) (S : SpectralPort ι)
    (r : ℝ) (f : j→ℝ→ℝ) :
    (∑ i∈s, dressedSignedSpec S r (f i))=dressedSignedSpec S r (fun t => ∑ i∈s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dressedSignedSpec_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha,ih,dressedSignedSpec_add]

def dressedBodyGram (S : SpectralPort ι) (r : ℝ) :=
  dressedSignedSpec S r fun t => dressedFluxScale S |t|

def actualPositiveBodyReturn (S : SpectralPort ι) (B : Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ) :=
  ∑ i, S.p i • (B+S.mass i • (1:Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ))⁻¹

theorem dressed_body_gram_actual_impedance (S : SpectralPort ι) (r : ℝ) :
    dressedBodyGram S r=(2:ℝ) •
      (dressedBodyMagnitude S r*actualPositiveBodyReturn S (dressedBodyMagnitude S r)) := by
  have hi (i : ι) :
      (dressedBodyMagnitude S r+S.mass i • (1:Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ))⁻¹ =
      dressedSignedSpec S r (fun t => (|t|+S.mass i)⁻¹) := by
    rw [dressedBodyMagnitude,←dressedSignedSpec_const S r (S.mass i),dressedSignedSpec_add]
    exact dressedSignedSpec_inv S r _ (fun t =>
      (add_pos_of_nonneg_of_pos (abs_nonneg t) (S.positive i)).ne')
  unfold actualPositiveBodyReturn
  simp_rw [hi,dressedSignedSpec_scaled]
  rw [dressedSignedSpec_finset,dressedBodyMagnitude,dressedSignedSpec_mul,dressedSignedSpec_scaled]
  unfold dressedBodyGram
  congr
  funext t
  simp only [dressedFluxScale,dressedPhi,div_eq_mul_inv,add_comm (S.mass _) |t|]
  ring

theorem actual_dressed_kinetic_root_square (S : SpectralPort ι) (r : ℝ) :
    dressedBodyGramRoot S r*dressedBodyGramRoot S r=dressedBodyGram S r := by
  unfold dressedBodyGramRoot dressedBodyGram
  rw [dressedSignedSpec_mul]
  have hk (t : ℝ) : 0≤dressedFluxScale S |t| := by
    by_cases ht : t=0
    · simp [ht,dressedFluxScale]
    · exact (dressedFluxScale_positive S (abs_pos.2 ht)).le
  have hf : (fun t : ℝ => Real.sqrt (dressedFluxScale S |t|) *
      Real.sqrt (dressedFluxScale S |t|))=(fun t => dressedFluxScale S |t|) := by
    funext t
    rw [←pow_two,Real.sq_sqrt (hk t)]
  rw [hf]

theorem dressedBodyGram_positive (S : SpectralPort ι) (r : ℝ) : (dressedBodyGram S r).PosDef :=
  dressedSignedSpec_positive_of_all S r _
    (fun j => dressedFluxScale_positive S (abs_pos.2 (actual_real_signed_body_eigen_ne S r j)))

theorem signedPairConjugate_smul (a : ℝ)
    (A : Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ) :
    signedPairConjugate (a • A)=a • signedPairConjugate A := by
  unfold signedPairConjugate
  simp only [Matrix.mul_smul,Matrix.smul_mul]

theorem signedPairConjugate_add (A B : Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ) :
    signedPairConjugate (A+B)=signedPairConjugate A+signedPairConjugate B := by
  simp [signedPairConjugate,Matrix.mul_add,Matrix.add_mul]

theorem signedPairConjugate_one :
    signedPairConjugate (1:Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ)=1 := by
  simp [signedPairConjugate,signedBodyQuarterTurn_orthogonal]

theorem signedPairConjugate_inv (A : Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ)
    (hA : IsUnit A) : signedPairConjugate A⁻¹=(signedPairConjugate A)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [←signedPairConjugate_mul,Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det A).mp hA),signedPairConjugate_one]

private theorem signedPairConjugate_finset {j : Type*} (s : Finset j)
    (A : j→Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ) :
    signedPairConjugate (∑ i∈s,A i)=∑ i∈s,signedPairConjugate (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signedPairConjugate]
  | @insert i s hi ih => simp only [Finset.sum_insert hi,signedPairConjugate_add,ih]

theorem signedPairConjugate_actual_Gram (S : SpectralPort ι) (r : ℝ) :
    signedPairConjugate (dressedBodyGram S r)=dressedBodyGram S r := by
  rw [dressed_body_gram_actual_impedance,signedPairConjugate_smul,signedPairConjugate_mul,
    signedPairConjugate_magnitude]
  unfold actualPositiveBodyReturn
  rw [signedPairConjugate_finset]
  apply congrArg ((2:ℝ) • ·)
  apply congrArg (dressedBodyMagnitude S r * ·)
  apply Finset.sum_congr rfl
  intro i _
  have hP : (dressedBodyMagnitude S r+S.mass i •
      (1:Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ)).PosDef := by
    exact (actual_dressed_magnitude_positive S r).add_posSemidef
      (Matrix.PosSemidef.one.smul (S.positive i).le)
  rw [signedPairConjugate_smul,signedPairConjugate_inv _ hP.isUnit,signedPairConjugate_add,
    signedPairConjugate_magnitude,signedPairConjugate_smul,signedPairConjugate_one]

private theorem dressed_quarterturn_conjugate_positive
    (A : Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ) (hA : A.PosDef) :
    (signedPairConjugate A).PosDef := by
  have hj : Function.Injective (signedBodyQuarterTurn ι).mulVec := by
    intro x y hxy
    have he := congrArg (fun v => (signedBodyQuarterTurn ι)ᵀ *ᵥ v) hxy
    simpa only [Matrix.mulVec_mulVec,signedBodyQuarterTurn_orthogonal,Matrix.one_mulVec] using he
  simpa [signedPairConjugate] using hA.conjTranspose_mul_mul_same hj

theorem signedPairConjugate_actual_Gram_root (S : SpectralPort ι) (r : ℝ) :
    signedPairConjugate (dressedBodyGramRoot S r)=dressedBodyGramRoot S r := by
  let R := dressedBodyGramRoot S r
  have hR : R.PosDef := actual_dressed_gram_root_positive S r
  have hC : (signedPairConjugate R).PosDef := dressed_quarterturn_conjugate_positive R hR
  have hs : (signedPairConjugate R)^2=R^2 := by
    simp only [pow_two,←signedPairConjugate_mul,R,actual_dressed_kinetic_root_square,
      signedPairConjugate_actual_Gram]
  calc
    signedPairConjugate R=CFC.sqrt ((signedPairConjugate R)^2) :=
      (CFC.sqrt_sq _ hC.posSemidef.nonneg).symm
    _=CFC.sqrt (R^2) := by rw [hs]
    _=R := CFC.sqrt_sq R hR.posSemidef.nonneg

#print axioms dressed_body_gram_actual_impedance
#print axioms actual_dressed_kinetic_root_square
#print axioms signedPairConjugate_actual_Gram_root
end SAQG.Full.Dynamics
