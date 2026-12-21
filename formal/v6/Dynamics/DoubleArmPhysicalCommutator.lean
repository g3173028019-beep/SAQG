import Dynamics.DoubleArmFiniteSpinLie
import Dynamics.DoubleArmLowLadder

/-! Finite canonical commutator and number correction in the actual
normalized polarized physical basis. The real skew momentum is
i times the physical Hermitian momentum; its minus square is p². -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1000000

def rescaledPhysicalSkew (N : ℕ) : RealLoad N :=
  (Real.sqrt (spinJ N))⁻¹ • skewMagneticSpin N

theorem actual_rescaled_commutator (N : ℕ) (hN : 0 < N) :
    (rescaledPhysicalSpinThree N)*(rescaledPhysicalSkew N)-
      (rescaledPhysicalSkew N)*(rescaledPhysicalSpinThree N) =
        -((spinJ N)⁻¹ • spinOne N) := by
  have hj := spinJ_pos hN
  let r := (Real.sqrt (spinJ N))⁻¹
  have hr : r*r=(spinJ N)⁻¹ := by
    rw [← pow_two]
    unfold r
    rw [inv_pow,Real.sq_sqrt hj.le]
  unfold rescaledPhysicalSpinThree rescaledPhysicalSkew
  change (r • spinThree N)*(r • skewMagneticSpin N)-(r • skewMagneticSpin N)*(r • spinThree N) = _
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [← smul_sub,actual_magnetic_skew_commutator N,hr,smul_neg]

/-- On a genuine normalized number state, the dimensionless real
commutator plus I is precisely the finite k/j correction. Multiplying
the skew axis by -i gives the source's complex [q,p]. -/
theorem actual_rescaled_commutator_number_error (N : ℕ) (hN : 0 < N) (i : Fin (N+1)) :
    ((rescaledPhysicalSpinThree N)*(rescaledPhysicalSkew N)-
      (rescaledPhysicalSkew N)*(rescaledPhysicalSpinThree N)+1) *ᵥ rotatedUnitState N i =
        ((i.val:ℝ)/spinJ N) • rotatedUnitState N i := by
  have hj := spinJ_pos hN
  rw [actual_rescaled_commutator N hN,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.neg_mulVec,
    Matrix.smul_mulVec,actual_low_rotated_number,smul_smul]
  funext n
  simp only [Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [hj.ne']
  <;> ring

/-- The source's p²+q² identity has the literal finite Casimir correction
k²/j on every original number eigenstate. -/
theorem actual_rescaled_position_momentum_number_identity (N : ℕ) (hN : 0 < N)
    (i : Fin (N+1)) :
    ((rescaledPhysicalSpinThree N)^2-(rescaledPhysicalSkew N)^2) *ᵥ rotatedUnitState N i =
      (1+2*(i.val:ℝ)-(i.val:ℝ)^2/spinJ N) • rotatedUnitState N i := by
  let j := spinJ N
  let r := (Real.sqrt j)⁻¹
  let A := spinOne N
  let Z := spinThree N
  let K := skewMagneticSpin N
  let u := rotatedUnitState N i
  have hj : 0 < j := spinJ_pos hN
  have hr : r*r=j⁻¹ := by
    rw [← pow_two]
    unfold r
    rw [inv_pow,Real.sq_sqrt hj.le]
  have hC := actual_full_finite_magnetic_casimir N
  change A^2+Z^2-K^2=(j*(j+1)) • (1:RealLoad N) at hC
  have hC' : Z^2-K^2=(j*(j+1)) • (1:RealLoad N)-A^2 := by
    calc
      _ = (A^2+Z^2-K^2)-A^2 := by abel
      _ = _ := by rw [hC]
  change ((r • Z)^2-(r • K)^2) *ᵥ u=_
  simp only [pow_two,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [← smul_sub,hr,← pow_two Z,← pow_two K]
  change (j⁻¹ • (Z^2-K^2)) *ᵥ u=_
  rw [hC',Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    pow_two,← Matrix.mulVec_mulVec]
  have hA : A *ᵥ u=(j-(i.val:ℝ)) • u := actual_low_rotated_number N i
  rw [hA,Matrix.mulVec_smul,hA,smul_smul]
  funext n
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change _ = (1+2*(i.val:ℝ)-(i.val:ℝ)*(i.val:ℝ)/j)*u n
  field_simp [hj.ne']
  <;> ring

#print axioms actual_rescaled_commutator
#print axioms actual_rescaled_commutator_number_error
#print axioms actual_rescaled_position_momentum_number_identity
end SAQG.Full.Dynamics.DoubleArm
