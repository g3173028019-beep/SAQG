import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! §23 literal finite positive holonomy preparation. If all its
nonzero cosine coefficients vanished, too many real columns would
be required to realize its orthogonal trigonometric Gram matrix. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix
variable {ι : Type*} [Fintype ι]

def twistFourierCoefficient (w θ : ι→ℝ) (k : ℕ) : ℝ :=
  ∑ i, w i*Real.cos ((k:ℝ)*θ i)

def twistColumnFrame (w θ : ι→ℝ) :
    Matrix (Fin (2*Fintype.card ι+1)) (ι⊕ι) ℝ :=
  fun r i => match i with
    | .inl j => Real.sqrt (w j)*Real.cos ((r.val:ℝ)*θ j)
    | .inr j => Real.sqrt (w j)*Real.sin ((r.val:ℝ)*θ j)

private theorem twist_gram_entry (w θ : ι→ℝ) (hw : ∀ i, 0≤w i)
    (a b : Fin (2*Fintype.card ι+1)) :
    (twistColumnFrame w θ*(twistColumnFrame w θ).transpose) a b =
      ∑ i, w i*Real.cos (((a.val:ℝ)-(b.val:ℝ))*θ i) := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.transpose_apply,twistColumnFrame]
  rw [sub_mul,Real.cos_sub]
  have h := Real.sq_sqrt (hw i)
  calc
    _ = (Real.sqrt (w i))^2*
        (Real.cos ((a.val:ℝ)*θ i)*Real.cos ((b.val:ℝ)*θ i)+
         Real.sin ((a.val:ℝ)*θ i)*Real.sin ((b.val:ℝ)*θ i)) := by ring
    _ = _ := by rw [h]

private theorem first_harmonic_cos_diff (u v : ℕ) (θ : ℝ) :
    Real.cos (((u:ℝ)-(v:ℝ))*θ)=Real.cos (((u-v+ (v-u):ℕ):ℝ)*θ) := by
  by_cases h : v≤u
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  · have h' : u≤v := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le h',zero_add,Nat.cast_sub h']
    rw [← Real.cos_neg (((v:ℝ)-(u:ℝ))*θ)]
    congr 1
    ring

theorem finite_twist_nonzero_harmonic (w θ : ι→ℝ) (hw : ∀ i, 0≤w i)
    (hw₁ : ∑ i, w i=1) :
    ∃ k : ℕ, 0<k ∧ k≤2*Fintype.card ι ∧ twistFourierCoefficient w θ k≠0 := by
  classical
  by_contra h
  push Not at h
  let V := twistColumnFrame w θ
  have hI : V*V.transpose=1 := by
    ext a b
    change (twistColumnFrame w θ*(twistColumnFrame w θ).transpose) a b=_
    rw [twist_gram_entry w θ hw]
    by_cases hab : a=b
    · subst b
      simp [hw₁]
    · rw [Matrix.one_apply_ne hab]
      simp_rw [first_harmonic_cos_diff]
      have hne : a.val≠b.val := fun eq => hab (Fin.ext eq)
      have hp : 0<a.val-b.val+(b.val-a.val) := by omega
      have hMax : a.val-b.val+(b.val-a.val)≤2*Fintype.card ι := by omega
      exact h _ hp hMax
  have H := Matrix.rank_mul_le_left V V.transpose
  rw [hI,Matrix.rank_one,Fintype.card_fin] at H
  have H' := H.trans (V.rank_le_card_width)
  simp only [Fintype.card_sum] at H'
  omega

theorem finite_twist_first_visible (w θ : ι→ℝ) (hw : ∀ i, 0≤w i) (hw₁ : ∑ i,w i=1) :
    ∃ k : ℕ, 0<k ∧ twistFourierCoefficient w θ k≠0 ∧
      ∀ j : ℕ, 0<j → j<k → twistFourierCoefficient w θ j=0 := by
  classical
  have hex : ∃ k : ℕ, 0<k ∧ twistFourierCoefficient w θ k≠0 := by
    obtain ⟨k,hk,_,hℓ⟩ := finite_twist_nonzero_harmonic w θ hw hw₁
    exact ⟨k,hk,hℓ⟩
  refine ⟨Nat.find hex,(Nat.find_spec hex).1,(Nat.find_spec hex).2,?_⟩
  intro j hj hjk
  by_contra hn
  exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨hj,hn⟩)) hjk

#print axioms finite_twist_nonzero_harmonic
#print axioms finite_twist_first_visible
end SAQG.Full.Dynamics
