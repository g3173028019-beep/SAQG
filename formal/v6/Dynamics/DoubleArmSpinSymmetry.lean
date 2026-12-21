import Dynamics.DoubleArmSpinCoordinates

/-! Matrix conditions of the literal source H_load, with no
restriction on the quiet diagonal beyond its measured even form. -/
noncomputable section
open Matrix Set MeasureTheory
open SAQG.Full.Dynamics
namespace SAQG.Full.Dynamics.DoubleArm

theorem splitWork_even (P : Support ℝ) (X a b z : ℝ) :
    splitWork P X a b (-z)=splitWork P X a b z := by
  unfold splitWork
  rw [show X+X*(-z)=X-X*z by ring,show X-X*(-z)=X+X*z by ring]
  exact congrArg (fun t : ℝ => t/2) (add_comm _ _)

theorem loadHamiltonian_symmetric (P : Support ℝ) (N : ℕ) (ν L X a b ħ Ω : ℝ) :
    (loadHamiltonian P N ν L X a b ħ Ω)ᵀ=loadHamiltonian P N ν L X a b ħ Ω := by
  unfold loadHamiltonian
  rw [Matrix.transpose_sub,Matrix.diagonal_transpose,Matrix.transpose_smul,spinOne_symmetric]

theorem loadHamiltonian_rev (P : Support ℝ) (N : ℕ) (ν L X a b ħ Ω : ℝ)
    (i j : Fin (N+1)) :
    loadHamiltonian P N ν L X a b ħ Ω i.rev j.rev=loadHamiltonian P N ν L X a b ħ Ω i j := by
  unfold loadHamiltonian
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,spinOne_rev]
  by_cases h : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    have he : quietPotential P N ν L X a b i.rev=quietPotential P N ν L X a b i := by
      unfold quietPotential
      rw [imbalance_rev,splitWork_even]
    rw [he]
  · have h' : i.rev≠j.rev := fun he => h (Fin.rev_injective he)
    rw [Matrix.diagonal_apply_ne _ h',Matrix.diagonal_apply_ne _ h]

theorem loadHamiltonian_offdiag (P : Support ℝ) (N : ℕ) (ν L X a b ħ Ω : ℝ)
    (hħ : 0<ħ) (hΩ : 0<Ω) (i j : Fin (N+1)) (h : i≠j) :
    loadHamiltonian P N ν L X a b ħ Ω i j≤0 := by
  unfold loadHamiltonian
  rw [Matrix.sub_apply,Matrix.diagonal_apply_ne _ h,Matrix.smul_apply,smul_eq_mul,zero_sub]
  exact neg_nonpos.2 (mul_nonneg (mul_nonneg hħ.le hΩ.le) (spinOne_nonneg N i j))

theorem loadHamiltonian_hops (P : Support ℝ) (N : ℕ) (ν L X a b ħ Ω : ℝ)
    (hħ : 0<ħ) (hΩ : 0<Ω) (i j : Fin (N+1)) (h : Adjacent i j) :
    loadHamiltonian P N ν L X a b ħ Ω i j<0 := by
  have hij : i≠j := by rintro rfl; rcases h with h|h <;> omega
  unfold loadHamiltonian
  rw [Matrix.sub_apply,Matrix.diagonal_apply_ne _ hij,Matrix.smul_apply,smul_eq_mul,zero_sub]
  exact neg_lt_zero.2 (mul_pos (mul_pos hħ hΩ) (spinOne_positive_on_adjacent N i j h))


#print axioms loadHamiltonian_symmetric
#print axioms loadHamiltonian_rev
#print axioms loadHamiltonian_hops
end SAQG.Full.Dynamics.DoubleArm
