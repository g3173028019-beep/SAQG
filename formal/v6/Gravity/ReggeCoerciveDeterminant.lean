import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A finite-dimensional quantitative determinant lower bound from the
literal sup-norm coercivity used by the Regge mesh. No eigenvalue or
positive-determinant lower bound is supplied: the inverse's entries are
bounded by testing coercivity on its columns and applying Leibniz. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 800000

theorem abs_matrix_det_le_factorial_bound {d : ℕ}
    (G : Matrix (Fin d) (Fin d) ℝ) (C : ℝ)
    (h : ∀ i j, |G i j|≤C) : |G.det|≤(d.factorial:ℝ)*C^d := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have term (σ : Equiv.Perm (Fin d)) : |Equiv.Perm.sign σ • (∏ i, G (σ i) i)|≤C^d := by
    rw [Units.smul_def,zsmul_eq_mul,abs_mul]
    have hs : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)|=1 := Equiv.Perm.sign_abs σ
    have hs' : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ):ℝ)|=1 := by exact_mod_cast hs
    rw [hs',one_mul,Finset.abs_prod]
    calc
      _ ≤ ∏ _ : Fin d, C := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)
      _ = _ := by simp
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin d), C^d := Finset.sum_le_sum (fun σ _ => term σ)
    _ = _ := by simp [Fintype.card_perm,nsmul_eq_mul]

theorem coercive_column_norm_bound {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (m : ℝ)
    (hm : 0<m) (hc : ∀ u : Fin d→ℝ, m*‖u‖^2 ≤ u ⬝ᵥ (G *ᵥ u))
    (u : Fin d→ℝ) : ‖u‖≤(d:ℝ)/m*‖G *ᵥ u‖ := by
  by_cases hz : ‖u‖=0
  · rw [hz]
    positivity
  have hp : 0<‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  have hdot : u ⬝ᵥ (G *ᵥ u) ≤ (d:ℝ)*(‖u‖*‖G *ᵥ u‖) := by
    change ∑ i : Fin d, u i*(G *ᵥ u) i ≤ _
    calc
      _ ≤ ∑ _ : Fin d, ‖u‖*‖G *ᵥ u‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm (G *ᵥ u) i)
            (abs_nonneg _) (norm_nonneg _))
      _ = _ := by simp [nsmul_eq_mul]
  have hcancel : m*‖u‖ ≤ (d:ℝ)*‖G *ᵥ u‖ := by
    apply le_of_mul_le_mul_right _ hp
    calc
      m*‖u‖*‖u‖ = m*‖u‖^2 := by ring
      _ ≤ _ := (hc u).trans hdot
      _ = _ := by ring
  have hh : ‖u‖≤((d:ℝ)*‖G *ᵥ u‖)/m := (le_div_iff₀ hm).2 (by rw [mul_comm ‖u‖ m]; exact hcancel)
  exact hh.trans_eq (by ring)

/-- A deliberately conservative, dimension-only inverse estimate. In the
applications d=2 or 3. Positivity chooses the geometric sign; no positive
uniform determinant margin enters the hypothesis. -/
theorem coercive_positive_gram_det_lower {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    (m : ℝ) (hm : 0<m) (hd : 0<G.det)
    (hc : ∀ u : Fin d→ℝ, m*‖u‖^2≤u ⬝ᵥ (G *ᵥ u)) :
    1≤((d.factorial:ℝ)*((d:ℝ)/m)^d)*G.det := by
  let N : Matrix (Fin d) (Fin d) ℝ := G.det⁻¹ • G.adjugate
  have hi : G*N=1 := by
    dsimp only [N]
    rw [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  have hj (j : Fin d) : ‖(Pi.single j (1:ℝ) : Fin d→ℝ)‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
    intro i
    by_cases he : i=j <;> simp [he]
  have hn (i j : Fin d) : |N i j|≤(d:ℝ)/m := by
    let u := N *ᵥ Pi.single j 1
    have hu : G *ᵥ u = Pi.single j 1 := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec]
    have hb := coercive_column_norm_bound G m hm hc u
    rw [hu] at hb
    have hentry : u i=N i j := by
      dsimp only [u]
      rw [Matrix.mulVec_single_one]
      rfl
    change ‖N i j‖≤_
    rw [←hentry]
    refine (norm_le_pi_norm u i).trans (hb.trans ?_)
    exact mul_le_of_le_one_right (by positivity) (hj j)
  have H := abs_matrix_det_le_factorial_bound N ((d:ℝ)/m) hn
  have he : G.det*N.det=1 := by rw [←Matrix.det_mul,hi,Matrix.det_one]
  calc
    1 = G.det*|N.det| := by rw [←abs_of_pos hd,←abs_mul,he,abs_one]
    _ ≤ G.det*(((d.factorial:ℝ)*((d:ℝ)/m)^d)) :=
      mul_le_mul_of_nonneg_left H hd.le
    _ = _ := mul_comm _ _

#print axioms abs_matrix_det_le_factorial_bound
#print axioms coercive_column_norm_bound
#print axioms coercive_positive_gram_det_lower
end
end SAQG.Sections.Gravity.ReggeInterpolation
