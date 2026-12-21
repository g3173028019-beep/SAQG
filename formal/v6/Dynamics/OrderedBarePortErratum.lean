import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum

/-! Literal diagnostic for the line immediately before (ord:bare):
in the resolvent convention H−iκ, the imaginary numerator of the inverse
of the free compression contains v₀. -/
namespace SAQG.Full.Dynamics
noncomputable section

theorem rigid_unit_free_inverse_keeps_compliance :
    let r : ℂ := ⟨1/2,1/2⟩
    let correct : ℂ := ⟨1,-1⟩
    let printed : ℂ := ⟨1,-2⟩
    r * correct = 1 ∧ r * printed ≠ 1 := by
  intro r correct printed
  constructor
  · apply Complex.ext <;> norm_num [r,correct,Complex.mul_re,Complex.mul_im]
  · intro h
    have hr := congrArg Complex.re h
    norm_num [r,printed,Complex.mul_re] at hr

#print axioms rigid_unit_free_inverse_keeps_compliance
end
end SAQG.Full.Dynamics
