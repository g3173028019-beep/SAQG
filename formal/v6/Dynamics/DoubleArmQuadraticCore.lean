import Dynamics.DoubleArmLowLadder
import Dynamics.DoubleArmCoreScalarLimit
import Dynamics.DoubleArmFiniteQuarticRail

/-! Actual quadratic quiet Hamiltonian in the same finite normalized
number states as the original guide. The displayed three scalars are
the very finite Schwinger square roots, not a substituted oscillator. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1600000

def rotatedNaturalState (N k : ℕ) : State N :=
  if h : k < N+1 then rotatedUnitState N ⟨k,h⟩ else 0

private theorem rotatedNaturalState_of_lt (N k : ℕ) (h : k < N+1) :
    rotatedNaturalState N k = rotatedUnitState N ⟨k,h⟩ := by simp [rotatedNaturalState,h]

def finitePositionSquareOn (N k : ℕ) : State N :=
  (finiteLeftHopping N k*finiteLeftHopping N (k-1)) • rotatedNaturalState N (k-2) +
  ((finiteLeftHopping N k)^2+(rescaledSchwingerHopping N k)^2) • rotatedNaturalState N k +
  (rescaledSchwingerHopping N k*rescaledSchwingerHopping N (k+1)) • rotatedNaturalState N (k+2)

private theorem actual_natural_basis_ladder (N k : ℕ) (hk : k < N) :
    rescaledPhysicalSpinThree N *ᵥ rotatedNaturalState N k =
      -((finiteLeftHopping N k) • rotatedNaturalState N (k-1)+
        (rescaledSchwingerHopping N k) • rotatedNaturalState N (k+1)) := by
  by_cases h : k=0
  · subst k
    have H := actual_low_rotated_ladder_vacuum N hk
    rw [rotatedNaturalState_of_lt N 0 (by omega),rotatedNaturalState_of_lt N 1 (by omega)]
    simpa [finiteLeftHopping] using H
  · let i : Fin (N+1) := ⟨k,by omega⟩
    have H := actual_low_rotated_ladder N i (Nat.pos_of_ne_zero h) hk
    rw [rotatedNaturalState_of_lt N k (by omega),rotatedNaturalState_of_lt N (k-1) (by omega),
      rotatedNaturalState_of_lt N (k+1) (by omega)]
    simpa [finiteLeftHopping,h,i] using H

theorem actual_natural_basis_transverse_squared (N k : ℕ) (hk : k+1 < N) :
    ((rescaledPhysicalSpinThree N)^2) *ᵥ rotatedNaturalState N k =
      finitePositionSquareOn N k := by
  rw [pow_two,← Matrix.mulVec_mulVec,actual_natural_basis_ladder N k (by omega),
    Matrix.mulVec_neg,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
    actual_natural_basis_ladder N (k-1) (by omega),actual_natural_basis_ladder N (k+1) hk]
  unfold finitePositionSquareOn
  by_cases h : k=0
  · subst k
    have h1 : finiteLeftHopping N 1=rescaledSchwingerHopping N 0 := by simp [finiteLeftHopping]
    rw [h1]
    funext i
    simp [finiteLeftHopping,Pi.smul_apply,smul_eq_mul]
    <;> ring
  · have h₁ : k-1+1=k := by omega
    have h₂ : k-1-1=k-2 := by omega
    have h₃ : k+1-1=k := by omega
    have h₄ : k+1+1=k+2 := by omega
    rw [h₁,h₂,h₃,h₄]
    have hl : rescaledSchwingerHopping N (k-1)=finiteLeftHopping N k := by simp [finiteLeftHopping,h]
    have hr : finiteLeftHopping N (k+1)=rescaledSchwingerHopping N k := by simp [finiteLeftHopping]
    rw [hl,hr]
    funext i
    simp only [Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

private theorem spinJ_imbalance_square (N : ℕ) (hN : 0 < N) :
    Matrix.diagonal (fun i : Fin (N+1) => spinJ N*(imbalance i)^2) =
      (spinJ N/(spinJ N+1)) • (rescaledPhysicalSpinThree N)^2 := by
  let j := spinJ N
  have hj : 0 < j := spinJ_pos hN
  have hj' : 0 < j+1 := by positivity
  have hT : rescaledPhysicalSpinThree N =
      Matrix.diagonal (fun i : Fin (N+1) => (Real.sqrt j)⁻¹ * magneticLabel i) := by
    classical
    ext i k
    by_cases h : i=k
    · subst k
      simp [rescaledPhysicalSpinThree,spinThree,j]
    · simp [rescaledPhysicalSpinThree,spinThree,Matrix.diagonal_apply_ne,h]
  rw [hT,Matrix.diagonal_pow]
  classical
  ext i k
  by_cases h : i=k
  · subst k
    simp only [Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,Pi.pow_apply]
    change j*(imbalance i)^2=j/(j+1)*((Real.sqrt j)⁻¹*magneticLabel i)^2
    have e : spinRadius N = Real.sqrt j * Real.sqrt (j+1) :=
      Real.sqrt_mul hj.le (j+1)
    unfold imbalance
    rw [e,mul_pow,inv_pow,Real.sq_sqrt hj.le,div_pow,mul_pow,Real.sq_sqrt hj.le,Real.sq_sqrt hj'.le]
    field_simp [hj.ne',hj'.ne']
  · simp [Matrix.diagonal_apply_ne,h]

theorem actual_quiet_quadratic_core_matrix (P : GuideSupport) (N k : ℕ)
    (ν L X a b d ħ Ω : ℝ) (hd : 0 < d) (hg : ∀ i ∈ P.levels, d ≤ i.mass^2)
    (hk : k+1 < N) :
    (quadraticQuietSpinHamiltonian P N ν L X a b d ħ Ω hd hg) *ᵥ rotatedNaturalState N k =
      (ν*L*(quietQuadratic P X a b d hd hg)*(spinJ N/(spinJ N+1))) • finitePositionSquareOn N k +
      (ħ*Ω*(k:ℝ)) • rotatedNaturalState N k := by
  let B := quietQuadratic P X a b d hd hg
  let j := spinJ N
  let T := rescaledPhysicalSpinThree N
  let u := rotatedNaturalState N k
  have hNumber : spinOne N *ᵥ u=(j-(k:ℝ)) • u := by
    unfold u
    rw [rotatedNaturalState_of_lt N k (by omega)]
    exact actual_low_rotated_number N ⟨k,by omega⟩
  have hQ : quadraticQuietSpinHamiltonian P N ν L X a b d ħ Ω hd hg =
      ((ν*L*B) • Matrix.diagonal (fun i=>j*(imbalance i)^2)+(ħ*Ω*j) • 1) -
      (ħ*Ω) • spinOne N := by
    classical
    unfold quadraticQuietSpinHamiltonian
    congr 1
    ext i r
    by_cases h : i=r
    · subst r
      simp only [Matrix.diagonal_apply_eq,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,
        mul_one]
      unfold B j
      ring
    · simp [Matrix.diagonal_apply_ne,Matrix.one_apply_ne,h]
  rw [hQ,show Matrix.diagonal (fun i : Fin (N+1) => j*(imbalance i)^2) =
      (j/(j+1)) • T^2 from spinJ_imbalance_square N (by omega),
    Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,Matrix.one_mulVec]
  change (ν*L*B) • ((j/(j+1)) • (T^2 *ᵥ u))+(ħ*Ω*j) • u-(ħ*Ω) • (spinOne N *ᵥ u) = _
  rw [hNumber,show (T^2) *ᵥ u=finitePositionSquareOn N k from actual_natural_basis_transverse_squared N k hk]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  change (ν*L*B)*(j/(j+1)*finitePositionSquareOn N k i)+ħ*Ω*j*u i-
    ħ*Ω*((j-(k:ℝ))*u i)=(ν*L*B*(j/(j+1)))*finitePositionSquareOn N k i+ħ*Ω*(k:ℝ)*u i
  ring

#print axioms actual_natural_basis_transverse_squared
#print axioms actual_quiet_quadratic_core_matrix
end SAQG.Full.Dynamics.DoubleArm
