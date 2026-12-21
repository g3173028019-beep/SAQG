import Dynamics.DoubleArmPhysicalGround

/-! Reflection of the unique actual prepared ground. Applying the
reflection twice fixes the positive scale without re-expanding the
moving guide work or numeral norm. -/
noncomputable section
open Matrix Set
open SAQG.Full.Dynamics
namespace SAQG.Full.Dynamics.DoubleArm

private theorem reflection_eigen (H : RealLoad N) (v : State N) (E : ℝ)
    (hR : ∀ i j, H i.rev j.rev=H i j) (hEig : H *ᵥ v=E • v) :
    H *ᵥ (fun i => v i.rev)=E • (fun i => v i.rev) := by
  funext i
  change (∑ j, H i j*v j.rev)=E*v i.rev
  calc
    _ = ∑ j : Fin (N+1), H i j.rev*v j.rev.rev :=
      (Equiv.sum_comp (@Fin.revPerm (N+1)) (fun j => H i j*v j.rev)).symm
    _ = ∑ j, H i.rev j*v j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.rev_rev]
      congr 1
      simpa only [Fin.rev_rev] using hR i.rev j
    _ = _ := congrFun hEig i.rev

theorem positive_simple_ground_reflection (H : RealLoad N) (v : State N) (E : ℝ)
    (hR : ∀ i j, H i.rev j.rev=H i j) (hEig : H *ᵥ v=E • v)
    (hp : ∀ i, 0<v i)
    (hs : ∀ w : State N, H *ᵥ w=E • w → ∃ t : ℝ, w=t • v) :
    ∀ i, v i.rev=v i := by
  obtain ⟨t,ht⟩ := hs (fun i => v i.rev) (reflection_eigen H v E hR hEig)
  have H (i : Fin (N+1)) : v i.rev=t*v i := congrFun ht i
  have ht₀ : 0<t := by
    have h := H (0:Fin (N+1))
    have e : 0<t*v 0 := by rw [← h]; exact hp (0:Fin (N+1)).rev
    exact pos_of_mul_pos_left e (hp 0).le
  have h₂ := H ((0:Fin (N+1)).rev)
  rw [Fin.rev_rev,H 0] at h₂
  have hh : (1:ℝ)*v 0=t^2*v 0 := by simpa only [one_mul,pow_two,mul_assoc] using h₂
  have ht₂ : t^2=1 := (mul_right_cancel₀ (hp 0).ne' hh).symm
  have ht₁ : t=1 := (sq_eq_sq₀ ht₀.le zero_le_one).1 (by simpa using ht₂)
  intro i
  rw [H i,ht₁,one_mul]

set_option maxHeartbeats 500000 in
theorem exact_balanced_ground_mean (N : ℕ) (v : State N) (hR : ∀ i, v i.rev=v i) :
    magneticMean v=0 := by
  unfold magneticMean
  have h : (∑ i : Fin (N+1), (v i.rev)^2*imbalance i.rev)=
      (∑ i : Fin (N+1), (v i)^2*imbalance i) :=
    Equiv.sum_comp (@Fin.revPerm (N+1)) (fun i => (v i)^2*imbalance i)
  simp only [hR,imbalance_rev,mul_neg,Finset.sum_neg_distrib] at h
  linarith only [h]

theorem physical_ground_reflection_and_zero_mean (P : Support ℝ) (N : ℕ)
    (ν L X a b ħ Ω : ℝ) (hħ : 0<ħ) (hΩ : 0<Ω) :
    let H := loadHamiltonian P N ν L X a b ħ Ω
    ∃ E : ℝ, ∃ v : State N, normSq v=1 ∧ (∀ i, 0<v i) ∧ H *ᵥ v=E • v ∧
      (∀ i, v i.rev=v i) ∧ magneticMean v=0 ∧
      (∀ w, E*normSq w≤energy H w) ∧
      ∀ w : State N, H *ᵥ w=E • w → ∃ t : ℝ, w=t • v := by
  intro H
  obtain ⟨E,v,hv,hp,he,hl,hu⟩ := physical_ground_state P N ν L X a b ħ Ω hħ hΩ
  have hR : ∀ i j, H i.rev j.rev=H i j := loadHamiltonian_rev P N ν L X a b ħ Ω
  have heR := positive_simple_ground_reflection H v E hR he hp hu
  exact ⟨E,v,hv,hp,he,heR,exact_balanced_ground_mean N v heR,hl,hu⟩

#print axioms physical_ground_reflection_and_zero_mean
end SAQG.Full.Dynamics.DoubleArm
