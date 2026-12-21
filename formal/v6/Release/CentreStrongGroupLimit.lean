import Release.L2StrongCutoffLimit

/-! Once strong convergence from the functional calculus is established,
the contractive cutoff group law and norm preservation survive the limit.
This does not assert the separate retarded PDE statement. -/
namespace SAQG.Release.CentreStrongGroupLimit
open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem clm_contractive {A : H→L[ℂ]H} (hA : ‖A‖≤1) (x y : H) :
    dist (A x) (A y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,←A.map_sub]
  exact (A.le_opNorm _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (norm_nonneg (x-y)))

theorem composition_strong_limit (A B : ℕ→H→L[ℂ]H) (A₀ B₀ : H→H)
    (hA : ∀ n, ‖A n‖≤1)
    (hAl : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (A₀ x)))
    (hBl : ∀ x, Tendsto (fun n => B n x) atTop (𝓝 (B₀ x))) (x : H) :
    Tendsto (fun n => A n (B n x)) atTop (𝓝 (A₀ (B₀ x))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hd := (tendsto_iff_dist_tendsto_zero.mp (hBl x)).add
    (tendsto_iff_dist_tendsto_zero.mp (hAl (B₀ x)))
  apply squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa only [zero_add] using hd)
  intro n
  exact (dist_triangle _ (A n (B₀ x)) _).trans
    (add_le_add_left (clm_contractive (hA n) (B n x) (B₀ x)) _)

theorem norm_preserving_group_limit (U : ℕ→ℝ→H→L[ℂ]H) (V : ℝ→H→H)
    (hN : ∀ n t x, ‖U n t x‖=‖x‖)
    (hO : ∀ n x, U n 0 x=x)
    (hG : ∀ n t s x, U n (t+s) x=U n t (U n s x))
    (hS : ∀ t x, Tendsto (fun n => U n t x) atTop (𝓝 (V t x))) :
    (∀ x, V 0 x=x) ∧ (∀ t s x, V (t+s) x=V t (V s x)) ∧
    (∀ t x, ‖V t x‖=‖x‖) ∧ (∀ t, Function.Bijective (V t)) := by
  have hO' (x : H) : V 0 x=x :=
    tendsto_nhds_unique (hS 0 x)
      (by simpa only [hO] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)))
  have hG' (t s : ℝ) (x : H) : V (t+s) x=V t (V s x) := by
    have hA (n : ℕ) : ‖U n t‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun y => by simp only [hN n t y,one_mul,le_refl])
    have h := composition_strong_limit (fun n => U n t) (fun n => U n s)
      (V t) (V s) hA (hS t) (hS s) x
    exact tendsto_nhds_unique (by simpa only [hG] using hS (t+s) x) h
  have hN' (t : ℝ) (x : H) : ‖V t x‖=‖x‖ := by
    have h := continuous_norm.continuousAt.tendsto.comp (hS t x)
    exact tendsto_nhds_unique (by simpa only [Function.comp_def,hN] using h) tendsto_const_nhds
  have hL (t : ℝ) : Function.LeftInverse (V (-t)) (V t) := by
    intro x
    rw [←hG',neg_add_cancel,hO']
  have hR (t : ℝ) : Function.RightInverse (V (-t)) (V t) := by
    intro x
    rw [←hG',add_neg_cancel,hO']
  exact ⟨hO',hG',hN',fun t => ⟨(hL t).injective,(hR t).surjective⟩⟩

#print axioms composition_strong_limit
#print axioms norm_preserving_group_limit
end SAQG.Release.CentreStrongGroupLimit
