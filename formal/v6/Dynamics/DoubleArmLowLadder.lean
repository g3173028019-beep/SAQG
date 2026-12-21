import Dynamics.DoubleArmRotatedNorm
import Dynamics.DoubleArmLadderScaling

/-! Original polarized finite-spin ladder in its physical norm,
with the explicit fixed-index oscillator rate. The sign of the
position coordinate is chosen by the real direction-one basis. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1400000

def rescaledPhysicalSpinThree (N : ℕ) : RealLoad N :=
  (Real.sqrt (spinJ N))⁻¹ • spinThree N

/-- The polarized number loss is exact on the normalized finite
states; there is no oscillator approximation in this term. -/
theorem actual_low_rotated_number (N : ℕ) (i : Fin (N+1)) :
    spinOne N *ᵥ rotatedUnitState N i=(spinJ N-(i.val:ℝ)) • rotatedUnitState N i := by
  unfold rotatedUnitState
  rw [Matrix.mulVec_smul,rotatedMagneticState_exact_direction_one,smul_smul,smul_smul,mul_comm]

theorem actual_low_rotated_ladder (N : ℕ) (i : Fin (N+1)) (hi₀ : 0 < i.val) (hiN : i.val<N) :
    let l : Fin (N+1) := ⟨i.val-1,by omega⟩
    let r : Fin (N+1) := ⟨i.val+1,by omega⟩
    rescaledPhysicalSpinThree N *ᵥ rotatedUnitState N i =
      -((rescaledSchwingerHopping N l.val) • rotatedUnitState N l+
        (rescaledSchwingerHopping N i.val) • rotatedUnitState N r) := by
  intro l r
  let a := Real.sqrt (normSq (rotatedMagneticState N 0))
  let b := Real.sqrt (spinJ N)
  have H := rotatedMagneticState_direction_three_interior N i hi₀ hiN
  change spinThree N *ᵥ rotatedMagneticState N i=
    -((hopping N l.val) • rotatedMagneticState N l+(hopping N i.val) • rotatedMagneticState N r) at H
  unfold rescaledPhysicalSpinThree rotatedUnitState
  rw [Matrix.smul_mulVec,Matrix.mulVec_smul,H]
  change b⁻¹ • (a⁻¹ • -((hopping N l.val) • rotatedMagneticState N l+
    (hopping N i.val) • rotatedMagneticState N r)) =
      -((hopping N l.val/b) • (a⁻¹ • rotatedMagneticState N l)+
        (hopping N i.val/b) • (a⁻¹ • rotatedMagneticState N r))
  have hc (t : ℝ) : b⁻¹*(a⁻¹*t)=(t/b)*a⁻¹ := by ring
  simp only [smul_neg,smul_add,smul_smul,hc]

theorem actual_low_rotated_ladder_vacuum (N : ℕ) (hN : 0<N) :
    let r : Fin (N+1) := ⟨1,by omega⟩
    rescaledPhysicalSpinThree N *ᵥ rotatedUnitState N 0 =
      -((rescaledSchwingerHopping N 0) • rotatedUnitState N r) := by
  intro r
  let a := Real.sqrt (normSq (rotatedMagneticState N 0))
  let b := Real.sqrt (spinJ N)
  have H := rotatedMagneticState_direction_three_zero N hN
  change spinThree N *ᵥ rotatedMagneticState N 0=
    -((hopping N 0) • rotatedMagneticState N r) at H
  unfold rescaledPhysicalSpinThree rotatedUnitState
  rw [Matrix.smul_mulVec,Matrix.mulVec_smul,H]
  change b⁻¹ • (a⁻¹ • -((hopping N 0) • rotatedMagneticState N r)) =
      -((hopping N 0/b) • (a⁻¹ • rotatedMagneticState N r))
  have hc (t : ℝ) : b⁻¹*(a⁻¹*t)=(t/b)*a⁻¹ := by ring
  simp only [smul_neg,smul_smul,hc]

theorem rotatedUnitState_distinct_orthogonal (N : ℕ) (i j : Fin (N+1)) (hij : i≠j) :
    rotatedUnitState N i ⬝ᵥ rotatedUnitState N j=0 := by
  unfold rotatedUnitState
  rw [smul_dotProduct,dotProduct_smul,rotatedMagneticState_distinct_orthogonal N i j hij]
  simp

private theorem normSq_two_orthogonal (u v : State N) (a b : ℝ)
    (hu : normSq u=1) (hv : normSq v=1) (h : u⬝ᵥv=0) : normSq (a • u+b • v)=a^2+b^2 := by
  unfold normSq at hu hv ⊢
  have h' : v⬝ᵥu=0 := by rw [dotProduct_comm,h]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,hu,hv,h,h',mul_zero,add_zero,zero_add,mul_one]
  ring

theorem actual_low_rotated_ladder_quadratic_error (N : ℕ) (i : Fin (N+1))
    (hi₀ : 0 < i.val) (hiN : i.val+1<N) :
    let l : Fin (N+1) := ⟨i.val-1,by omega⟩
    let r : Fin (N+1) := ⟨i.val+1,by omega⟩
    normSq ((rescaledPhysicalSpinThree N *ᵥ rotatedUnitState N i)+
      ((limitingPositionHopping l.val) • rotatedUnitState N l+
       (limitingPositionHopping i.val) • rotatedUnitState N r)) ≤
      (limitingPositionHopping l.val*((l.val:ℝ)/(N:ℝ)))^2+
      (limitingPositionHopping i.val*((i.val:ℝ)/(N:ℝ)))^2 := by
  intro l r
  let u := rotatedUnitState N l
  let v := rotatedUnitState N r
  have hN : 0<N := by omega
  have hL : l.val≤N := Nat.le_of_lt_succ l.isLt
  have hI : i.val≤N := Nat.le_of_lt_succ i.isLt
  let A := limitingPositionHopping l.val-rescaledSchwingerHopping N l.val
  let B := limitingPositionHopping i.val-rescaledSchwingerHopping N i.val
  have hLR : l≠r := by
    intro h
    have h' := congrArg Fin.val h
    change i.val-1=i.val+1 at h'
    omega
  have H := actual_low_rotated_ladder N i hi₀ (by omega)
  change rescaledPhysicalSpinThree N *ᵥ rotatedUnitState N i =
    -((rescaledSchwingerHopping N l.val) • u+(rescaledSchwingerHopping N i.val) • v) at H
  have he : -(rescaledSchwingerHopping N l.val • u+rescaledSchwingerHopping N i.val • v)+
      (limitingPositionHopping l.val • u+limitingPositionHopping i.val • v)=(A • u+B • v) := by
    unfold A B
    funext r
    simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change normSq ((rescaledPhysicalSpinThree N *ᵥ rotatedUnitState N i)+
    ((limitingPositionHopping l.val) • u+(limitingPositionHopping i.val) • v))≤_
  rw [H,he,normSq_two_orthogonal u v A B
    (rotatedUnitState_unit_low N l (by change i.val-1<N; omega))
    (rotatedUnitState_unit_low N r hiN) (rotatedUnitState_distinct_orthogonal N l r hLR)]
  have hA := actual_rescaled_schwinger_hopping_error N l.val hN hL
  have hB := actual_rescaled_schwinger_hopping_error N i.val hN hI
  exact add_le_add (pow_le_pow_left₀ hA.1 hA.2 _) (pow_le_pow_left₀ hB.1 hB.2 _)

#print axioms actual_low_rotated_number
#print axioms actual_low_rotated_ladder
#print axioms actual_low_rotated_ladder_vacuum
#print axioms actual_low_rotated_ladder_quadratic_error
end SAQG.Full.Dynamics.DoubleArm
