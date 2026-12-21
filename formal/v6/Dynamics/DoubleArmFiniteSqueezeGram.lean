import Dynamics.DoubleArmFiniteSpinLie

/-! Exact finite magnetic squeezed Gram and full spin second moment.
These identities act on the original finite real state, not on an
assumed oscillator basis or a postulated number-domain core. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1300000

def physicalMagneticSqueeze (N : ℕ) (s : ℝ) : RealLoad N :=
  s • spinThree N+s⁻¹ • skewMagneticSpin N

theorem physical_magnetic_squeeze_gram (N : ℕ) (s : ℝ) (hs : s≠0) :
    (physicalMagneticSqueeze N s)ᵀ*physicalMagneticSqueeze N s =
      s^2 • (spinThree N)^2-(s⁻¹)^2 • (skewMagneticSpin N)^2-spinOne N := by
  let Z := spinThree N
  let K := skewMagneticSpin N
  have hZ : Zᵀ=Z := by simp [Z,spinThree]
  have hK : Kᵀ= -K := skewMagneticSpin_transpose N
  have hS : (physicalMagneticSqueeze N s)ᵀ = s • Z-s⁻¹ • K := by
    unfold physicalMagneticSqueeze
    change (s • Z+s⁻¹ • K)ᵀ=_
    rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,hZ,hK,smul_neg]
    <;> exact (sub_eq_add_neg _ _).symm
  change (physicalMagneticSqueeze N s)ᵀ*(s • Z+s⁻¹ • K) = _
  rw [hS]
  simp only [sub_mul,mul_add,smul_mul_assoc,mul_smul_comm,pow_two]
  simp only [smul_sub,smul_smul,mul_inv_cancel₀ hs,inv_mul_cancel₀ hs,one_smul]
  have hC : Z*K-K*Z= -(spinOne N) := actual_magnetic_skew_commutator N
  change ((s*s) • (Z*Z)-(K*Z))+((Z*K)-(s⁻¹*s⁻¹) • (K*K)) =
    (s*s) • (Z*Z)-(s⁻¹*s⁻¹) • (K*K)-spinOne N
  calc
    _ = (s*s) • (Z*Z)-(s⁻¹*s⁻¹) • (K*K)+(Z*K-K*Z) := by abel
    _ = _ := by rw [hC] <;> exact (sub_eq_add_neg _ _).symm

theorem original_energy_gram (A : RealLoad N) (v : State N) :
    energy (Aᵀ*A) v=normSq (A *ᵥ v) := by
  unfold energy normSq
  rw [← Matrix.mulVec_mulVec]
  exact Matrix.dotProduct_transpose_mulVec A v (A *ᵥ v)

theorem original_energy_add (A B : RealLoad N) (v : State N) :
    energy (A+B) v=energy A v+energy B v := by
  unfold energy
  rw [Matrix.add_mulVec,dotProduct_add]

theorem original_energy_sub (A B : RealLoad N) (v : State N) :
    energy (A-B) v=energy A v-energy B v := by
  unfold energy
  rw [Matrix.sub_mulVec,dotProduct_sub]

theorem original_energy_smul (x : ℝ) (A : RealLoad N) (v : State N) :
    energy (x • A) v=x*energy A v := by
  unfold energy
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem original_energy_one (v : State N) : energy 1 v=normSq v := by
  unfold energy normSq
  rw [Matrix.one_mulVec]

theorem actual_magnetic_squeezed_norm_eq (N : ℕ) (s : ℝ) (hs : s≠0) (v : State N) :
    normSq (physicalMagneticSqueeze N s *ᵥ v) =
      s^2*normSq (spinThree N *ᵥ v)+(s⁻¹)^2*normSq (skewMagneticSpin N *ᵥ v)-
        energy (spinOne N) v := by
  let Z := spinThree N
  let K := skewMagneticSpin N
  have hZ : Zᵀ=Z := by simp [Z,spinThree]
  have hK : Kᵀ= -K := skewMagneticSpin_transpose N
  have hZQ : energy (Z^2) v=normSq (Z *ᵥ v) := by
    rw [pow_two,← original_energy_gram Z v,hZ]
  have hKQ : energy (K^2) v= -(normSq (K *ᵥ v)) := by
    have H := original_energy_gram K v
    rw [hK,neg_mul,show -(K*K)=(-1:ℝ) • (K*K) by rw [neg_one_smul],original_energy_smul] at H
    rw [pow_two]
    linarith only [H]
  rw [← original_energy_gram,physical_magnetic_squeeze_gram N s hs,
    original_energy_sub,original_energy_sub,original_energy_smul,original_energy_smul]
  change s^2*energy (Z^2) v-(s⁻¹)^2*energy (K^2) v-energy (spinOne N) v = _
  rw [hZQ,hKQ]
  ring

theorem actual_magnetic_three_norms_eq (N : ℕ) (v : State N) :
    normSq (spinOne N *ᵥ v)+normSq (spinThree N *ᵥ v)+
      normSq (skewMagneticSpin N *ᵥ v) = (spinJ N*(spinJ N+1))*normSq v := by
  let A := spinOne N
  let Z := spinThree N
  let K := skewMagneticSpin N
  have hA : Aᵀ=A := spinOne_symmetric N
  have hZ : Zᵀ=Z := by simp [Z,spinThree]
  have hK : Kᵀ= -K := skewMagneticSpin_transpose N
  have H := congrArg (fun M=>energy M v) (actual_full_finite_magnetic_casimir N)
  change energy (A^2+Z^2-K^2) v = _ at H
  rw [original_energy_sub,original_energy_add,original_energy_smul,original_energy_one] at H
  have hAQ : energy (A^2) v=normSq (A *ᵥ v) := by rw [pow_two,← original_energy_gram A v,hA]
  have hZQ : energy (Z^2) v=normSq (Z *ᵥ v) := by rw [pow_two,← original_energy_gram Z v,hZ]
  have hKQ : energy (K^2) v= -(normSq (K *ᵥ v)) := by
    have H' := original_energy_gram K v
    rw [hK,neg_mul,show -(K*K)=(-1:ℝ) • (K*K) by rw [neg_one_smul],original_energy_smul] at H'
    rw [pow_two]
    linarith only [H']
  rw [hAQ,hZQ,hKQ] at H
  exact (sub_neg_eq_add _ _).symm.trans H

#print axioms physical_magnetic_squeeze_gram
#print axioms actual_magnetic_squeezed_norm_eq
#print axioms actual_magnetic_three_norms_eq
end SAQG.Full.Dynamics.DoubleArm
