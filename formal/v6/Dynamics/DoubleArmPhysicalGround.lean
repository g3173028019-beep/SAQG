import Dynamics.DoubleArmSpinSymmetry

/-! The literal physical Schwinger Hamiltonian has an actual
stationary positive and simple bottom. Every strictly positive
magnetic preparation has strictly positive imbalance variance,
without presupposing reflection of the prepared state. -/
noncomputable section
open Matrix Set MeasureTheory SAQG.Full.Dynamics
namespace SAQG.Full.Dynamics.DoubleArm

theorem physical_ground_state (P : Support ℝ) (N : ℕ) (ν L X a b ħ Ω : ℝ)
    (hħ : 0<ħ) (hΩ : 0<Ω) :
    let H := loadHamiltonian P N ν L X a b ħ Ω
    ∃ E : ℝ, ∃ ψ : State N, normSq ψ=1 ∧ (∀ i, 0<ψ i) ∧ H *ᵥ ψ=E • ψ ∧
      (∀ w, E*normSq w≤energy H w) ∧
      ∀ w : State N, H *ᵥ w=E • w → ∃ t : ℝ, w=t • ψ :=
  real_jacobi_bottom (loadHamiltonian P N ν L X a b ħ Ω)
    (loadHamiltonian_symmetric P N ν L X a b ħ Ω)
    (loadHamiltonian_offdiag P N ν L X a b ħ Ω hħ hΩ)
    (loadHamiltonian_hops P N ν L X a b ħ Ω hħ hΩ)

def magneticMean (ψ : State N) : ℝ := ∑ i, (ψ i)^2*imbalance i

def magneticCenteredMoment (ψ : State N) (c : ℝ) : ℝ :=
  ∑ i, (ψ i)^2*(imbalance i-c)^2

theorem positive_centered_imbalance (N : ℕ) (hN : 0<N) (ψ : State N)
    (hψ : ∀ i, 0<ψ i) (c : ℝ) : 0<magneticCenteredMoment ψ c := by
  let i : Fin (N+1) := 0
  have hi : imbalance i≠0 := by
    change (0-spinJ N)/spinRadius N≠0
    exact div_ne_zero (by linarith [spinJ_pos hN]) (spinRadius_pos hN).ne'
  have hex : ∃ j : Fin (N+1), imbalance j≠c := by
    by_cases h : imbalance i=c
    · refine ⟨i.rev,?_⟩
      rw [imbalance_rev,← h]
      intro hc
      apply hi
      linarith
    · exact ⟨i,h⟩
  obtain ⟨k,hk⟩ := hex
  unfold magneticCenteredMoment
  exact (mul_pos (pow_pos (hψ k) _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))).trans_le
    (Finset.single_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin (N+1)))) =>
      mul_nonneg (sq_nonneg (ψ j)) (sq_nonneg (imbalance j-c))) (Finset.mem_univ k))

/-- Exact finite-spin quantum imbalance noise in the actual stationary
source. In fact the strictly positive centered moment holds about
every real putative mean, not just the one selected by the apparatus. -/
theorem physical_ground_unavoidable_variance (P : Support ℝ) (N : ℕ) (ν L X a b ħ Ω : ℝ)
    (hN : 0<N) (hħ : 0<ħ) (hΩ : 0<Ω) :
    let H := loadHamiltonian P N ν L X a b ħ Ω
    ∃ E : ℝ, ∃ ψ : State N, normSq ψ=1 ∧ H *ᵥ ψ=E • ψ ∧
      0<magneticCenteredMoment ψ (magneticMean ψ) ∧
      (∀ c : ℝ, 0<magneticCenteredMoment ψ c) ∧
      ∀ w : State N, H *ᵥ w=E • w → ∃ t : ℝ, w=t • ψ := by
  intro H
  obtain ⟨E,v,hv,hp,he,_,hu⟩ := physical_ground_state P N ν L X a b ħ Ω hħ hΩ
  have Hvar := positive_centered_imbalance N hN v hp
  exact ⟨E,v,hv,he,Hvar _,Hvar,hu⟩

#print axioms physical_ground_state
#print axioms physical_ground_unavoidable_variance
end SAQG.Full.Dynamics.DoubleArm
