import Dynamics.DoubleArmPhysicalCommutator

/-! The exact physical skew-axis step in the true rotated number basis.
Together with the transverse step, this gives the finite support of
the squeezed creation map without assuming an oscillator embedding. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1300000

theorem original_skew_is_polarized_commutator (N : ℕ) :
    spinOne N*spinThree N-spinThree N*spinOne N=skewMagneticSpin N := by
  classical
  ext i l
  unfold spinThree
  rw [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  unfold skewMagneticSpin
  rw [Matrix.sub_apply,Matrix.transpose_apply]
  unfold spinOne positiveMagneticHop
  by_cases h : i.val+1=l.val <;> by_cases h' : l.val+1=i.val
  · omega
  · simp only [h,h',if_true,if_false,sub_zero,magneticLabel]
    have e : (i.val:ℝ)+1=(l.val:ℝ) := by exact_mod_cast h
    linear_combination -(hopping N i.val)*e
  · simp only [h,h',if_true,if_false,zero_sub,magneticLabel]
    have e : (l.val:ℝ)+1=(i.val:ℝ) := by exact_mod_cast h'
    linear_combination (hopping N l.val)*e
  · simp [h,h']

private theorem rescaled_skew_is_spinOne_commutator (N : ℕ) :
    spinOne N*rescaledPhysicalSpinThree N-rescaledPhysicalSpinThree N*spinOne N =
      rescaledPhysicalSkew N := by
  unfold rescaledPhysicalSpinThree rescaledPhysicalSkew
  rw [mul_smul_comm,smul_mul_assoc,← smul_sub,original_skew_is_polarized_commutator]

theorem actual_rescaled_skew_ladder_interior (N : ℕ) (i : Fin (N+1))
    (hi₀ : 0 < i.val) (hiN : i.val < N) :
    let l : Fin (N+1) := ⟨i.val-1,by omega⟩
    let r : Fin (N+1) := ⟨i.val+1,by omega⟩
    rescaledPhysicalSkew N *ᵥ rotatedUnitState N i =
      -((rescaledSchwingerHopping N l.val) • rotatedUnitState N l) +
        (rescaledSchwingerHopping N i.val) • rotatedUnitState N r := by
  intro l r
  let A := spinOne N
  let Q := rescaledPhysicalSpinThree N
  let u := rotatedUnitState N i
  let v := rotatedUnitState N l
  let w := rotatedUnitState N r
  let L := rescaledSchwingerHopping N l.val
  let R := rescaledSchwingerHopping N i.val
  let j := spinJ N
  have H := actual_low_rotated_ladder N i hi₀ hiN
  change Q *ᵥ u= -(L • v+R • w) at H
  have hA : A *ᵥ u=(j-(i.val:ℝ)) • u := actual_low_rotated_number N i
  have hL : A *ᵥ v=(j-(l.val:ℝ)) • v := actual_low_rotated_number N l
  have hR : A *ᵥ w=(j-(r.val:ℝ)) • w := actual_low_rotated_number N r
  have hl : (l.val:ℝ)+1=(i.val:ℝ) := by
    exact_mod_cast (show l.val+1=i.val by change i.val-1+1=i.val; omega)
  have hr : (r.val:ℝ)=(i.val:ℝ)+1 := by exact_mod_cast (show r.val=i.val+1 by rfl)
  rw [← rescaled_skew_is_spinOne_commutator N,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  change A *ᵥ (Q *ᵥ u)-Q *ᵥ (A *ᵥ u)= -(L • v)+(R • w)
  rw [hA,Matrix.mulVec_smul,H,Matrix.mulVec_neg,Matrix.mulVec_add,
    Matrix.mulVec_smul,Matrix.mulVec_smul,hL,hR]
  funext n
  simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [hr,show (l.val:ℝ)=(i.val:ℝ)-1 by linarith only [hl]]
  ring

theorem actual_rescaled_skew_ladder_vacuum (N : ℕ) (hN : 0 < N) :
    let r : Fin (N+1) := ⟨1,by omega⟩
    rescaledPhysicalSkew N *ᵥ rotatedUnitState N 0 =
      (rescaledSchwingerHopping N 0) • rotatedUnitState N r := by
  intro r
  let A := spinOne N
  let Q := rescaledPhysicalSpinThree N
  let u := rotatedUnitState N 0
  let w := rotatedUnitState N r
  let R := rescaledSchwingerHopping N 0
  let j := spinJ N
  have H := actual_low_rotated_ladder_vacuum N hN
  change Q *ᵥ u= -(R • w) at H
  have hA : A *ᵥ u=j • u := by
    have h := actual_low_rotated_number N (0:Fin (N+1))
    change A *ᵥ u=(j-(0:ℝ)) • u at h
    simpa using h
  have hR : A *ᵥ w=(j-1) • w := by
    exact actual_low_rotated_number N r
  rw [← rescaled_skew_is_spinOne_commutator N,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  change A *ᵥ (Q *ᵥ u)-Q *ᵥ (A *ᵥ u)=R • w
  rw [hA,Matrix.mulVec_smul,H,Matrix.mulVec_neg,Matrix.mulVec_smul,hR]
  funext n
  simp only [Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms original_skew_is_polarized_commutator
#print axioms actual_rescaled_skew_ladder_interior
#print axioms actual_rescaled_skew_ladder_vacuum
end SAQG.Full.Dynamics.DoubleArm
