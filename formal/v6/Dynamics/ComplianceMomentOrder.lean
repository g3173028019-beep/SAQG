import Dynamics.ComplianceRigid

/-! §20 all inverse moments above the zero-frequency match. Monotone
adjacent moment ratios and the exact load derivative yield the strict
supporting inequality for every higher physical compliance moment. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace SAQG.Full.Dynamics.ComplianceCone

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (C : α → ℝ) (hC : Measurable C) (hC₀ : ∀ᵐ q ∂μ, 0 ≤ C q)

include hC hC₀ in
theorem adjacent_moment_ratio_mono (hμ : μ ≠ 0) (x : ℝ) (hx : 0 < x) :
    Monotone (fun n : ℕ => moment μ C x (n+1)/moment μ C x n) := by
  apply monotone_nat_of_le_succ
  intro n
  have H := moment_log_convex_discrete μ C hC hC₀ hμ x hx n
  apply (div_le_div_iff₀ (moment_pos μ C hC hC₀ hμ x hx n)
    (moment_pos μ C hC hC₀ hμ x hx (n+1))).2
  simpa only [pow_two,mul_comm] using H

include hC hC₀ in
theorem higher_ratio_strictAnti (hμ : μ ≠ 0) (j : ℕ) :
    StrictAntiOn (fun t => moment μ C t (j+3)/moment μ C t 2) (Ioi 0) := by
  let R := fun t => moment μ C t (j+3)/moment μ C t 2
  have D (t : ℝ) (ht : 0 < t) :
      HasDerivAt R
        ((-((j+3:ℕ):ℝ) * moment μ C t (j+4)*moment μ C t 2 -
          moment μ C t (j+3)*(-2*moment μ C t 3))/(moment μ C t 2)^2) t := by
    have Hu := moment_hasDeriv μ C hC hC₀ t ht (j+2)
    have Hl := moment_hasDeriv μ C hC hC₀ t ht 1
    have H := Hu.div Hl (moment_pos μ C hC hC₀ hμ t ht 2).ne'
    exact H
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · intro t ht
    exact (D t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht₀ : 0 < t := interior_subset ht
    rw [(D t ht₀).deriv]
    have hA := moment_pos μ C hC hC₀ hμ t ht₀ 2
    have hE := moment_pos μ C hC hC₀ hμ t ht₀ (j+4)
    have hD := moment_pos μ C hC hC₀ hμ t ht₀ (j+3)
    have H := adjacent_moment_ratio_mono μ C hC hC₀ hμ t ht₀ (show 2 ≤ j+3 by omega)
    have H' := (div_le_div_iff₀ hA hD).1 H
    have hp := mul_pos hE hA
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hA)
    have hj : (3:ℝ) ≤ ((j+3:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ j+3 by omega)
    have hh := mul_le_mul_of_nonneg_right hj hp.le
    nlinarith [H']

def higherTangent (s r : ℝ) (j : ℕ) : ℝ :=
  moment μ C s (j+2) - moment μ C r (j+2) -
    (((j+2:ℕ):ℝ)*(moment μ C r (j+3)/moment μ C r 2)) *
      (moment μ C s 1 - moment μ C r 1)

include hC hC₀ in
theorem higherTangent_strict_pos (hμ : μ ≠ 0) (s r : ℝ)
    (hs : 0 < s) (hr : 0 < r) (hne : s ≠ r) (j : ℕ) :
    0 < higherTangent μ C s r j := by
  let T := fun t => higherTangent μ C t r j
  let R := fun t => moment μ C t (j+3)/moment μ C t 2
  let n := ((j+2:ℕ):ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hM := higher_ratio_strictAnti μ C hC hC₀ hμ j
  have hD (t : ℝ) (ht : 0 < t) :
      HasDerivAt T (n*moment μ C t 2*(R r-R t)) t := by
    have H₁ := (moment_hasDeriv μ C hC hC₀ t ht (j+1)).sub_const (moment μ C r (j+2))
    have H₂ := (moment_hasDeriv μ C hC hC₀ t ht 0).sub_const (moment μ C r 1)
    convert H₁.sub (H₂.const_mul (n*R r)) using 1
    · rfl
    · simp only [zero_add, Nat.cast_one, neg_mul, one_mul]
      unfold R n
      have hn' := (moment_pos μ C hC hC₀ hμ t ht 2).ne'
      field_simp [hn'] <;> ring
  have hZero : T r = 0 := by unfold T higherTangent; ring
  change 0 < T s
  rw [← hZero]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ht : StrictAntiOn T (Icc s r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · intro t ht
        exact (hD t (hs.trans_le ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hp := hs.trans ht.1
        rw [(hD t hp).deriv]
        exact mul_neg_of_pos_of_neg (mul_pos hn (moment_pos μ C hC hC₀ hμ t hp 2))
          (sub_neg.2 (hM hp hr ht.2))
    exact ht ⟨le_rfl,hlt.le⟩ ⟨hlt.le,le_rfl⟩ hlt
  · have ht : StrictMonoOn T (Icc r s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro t ht
        exact (hD t (hr.trans_le ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hp := hr.trans ht.1
        rw [(hD t hp).deriv]
        exact mul_pos (mul_pos hn (moment_pos μ C hC hC₀ hμ t hp 2))
          (sub_pos.2 (hM hr hp ht.1))
    exact ht ⟨le_rfl,hgt.le⟩ ⟨hgt.le,le_rfl⟩ hgt

#print axioms adjacent_moment_ratio_mono
#print axioms higher_ratio_strictAnti
#print axioms higherTangent_strict_pos
end SAQG.Full.Dynamics.ComplianceCone
