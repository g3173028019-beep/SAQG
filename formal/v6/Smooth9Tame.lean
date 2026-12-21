import Smooth9Torus

/-! §9. Uniform inverse estimates. Differentiating Dg = I - (Du ∘ g) Dg
leaves precisely one highest-order term with coefficient bounded by r < 1.
The other terms consume one common frequency scale, not a product of high
norms. This is a spatial estimate for the genuine inverse, not a hypothesis
on its derivatives. -/
noncomputable section
open Function UnitAddTorus Finset
open scoped BigOperators Topology ContDiff NNReal
namespace SAQG.Sections.Gravity.Smooth9
open SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem inverse_differential {u g : X → X} (su : ContDiff ℝ ∞ u)
    (sg : ContDiff ℝ ∞ g) (iv : ∀ x, g x + u (g x) = x) :
    fderiv ℝ g = (fun _ => ContinuousLinearMap.id ℝ X) -
      (fun x => (fderiv ℝ u (g x)).comp (fderiv ℝ g x)) := by
  have E : g + u ∘ g = id := funext iv
  funext x
  have D := congrArg (fun f => fderiv ℝ f x) E
  change fderiv ℝ (g + u ∘ g) x = fderiv ℝ id x at D
  have a := su.differentiable (by simp)
  have b := sg.differentiable (by simp)
  rw [fderiv_add (b x) ((a.comp b) x),fderiv_comp x (a _) (b _),fderiv_id] at D
  exact eq_sub_iff_add_eq.mpr D

theorem inverse_differential_bound {u g : X → X} (su : ContDiff ℝ ∞ u)
    (sg : ContDiff ℝ ∞ g) (iv : ∀ x, g x + u (g x) = x) (x : X) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fderiv ℝ g) x‖ ≤
      1 + (∑ i ∈ range n, ((n.choose (i+1) : ℕ) : ℝ) *
           ‖iteratedFDeriv ℝ (i+1) (fderiv ℝ u ∘ g) x‖ *
           ‖iteratedFDeriv ℝ (n-(i+1)) (fderiv ℝ g) x‖) +
      ‖fderiv ℝ u (g x)‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ g) x‖ := by
  let A := fderiv ℝ u ∘ g
  let B := fderiv ℝ g
  let H := fun x => (A x).comp (B x)
  let I := fun _ : X => ContinuousLinearMap.id ℝ X
  have sa : ContDiff ℝ ∞ A := (su.fderiv_right (by simp)).comp sg
  have sb : ContDiff ℝ ∞ B := sg.fderiv_right (by simp)
  have sh : ContDiff ℝ ∞ H := sa.clm_comp sb
  have si : ContDiff ℝ ∞ I := contDiff_const
  have hb : ‖iteratedFDeriv ℝ n I x‖ ≤ 1 := by
    by_cases h : n = 0
    · rw [h,norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
    · unfold I
      rw [iteratedFDeriv_const_of_ne h]
      simp
  have bil := (ContinuousLinearMap.compL ℝ X X X).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    sa sb x (n:=n) (by simp) (ContinuousLinearMap.norm_compL_le _ _ _ _)
  rw [sum_range_succ',Nat.choose_zero_right,Nat.cast_one,one_mul,norm_iteratedFDeriv_zero,Nat.sub_zero] at bil
  have E : B = I - H := inverse_differential su sg iv
  calc
    ‖iteratedFDeriv ℝ n B x‖ = ‖iteratedFDeriv ℝ n I x - iteratedFDeriv ℝ n H x‖ := by
      rw [E,iteratedFDeriv_sub_apply (si.of_le (by simp)).contDiffAt (sh.of_le (by simp)).contDiffAt]
    _ ≤ 1 + ‖iteratedFDeriv ℝ n H x‖ := (norm_sub_le _ _).trans (add_le_add_left hb _)
    _ ≤ _ := by rw [add_assoc]; exact add_le_add_right bil 1

private theorem solve_linear (Y r S L : ℝ) (hr : r < 1) (hl : 1 ≤ L)
    (h : Y ≤ 1 + S*L + r*Y) : Y ≤ ((1+S)/(1-r))*L := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by linarith : 0 < 1-r)).mpr
  linarith

def tailCost (n : ℕ) (A B : ℝ) : ℝ :=
  ∑ i ∈ range n, ((n.choose (i+1) : ℕ) : ℝ) *
    ((Fintype.card (OrderedFinpartition (i+1)) : ℝ) * A * B^(i+1)) * B

theorem inverse_scaled (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r A : ℝ) (hr : r < 1) (ha : 0 ≤ A) (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (u g : X → X), ContDiff ℝ ∞ u → ContDiff ℝ ∞ g →
      (∀ x, g x + u (g x) = x) → ∀ x, ‖fderiv ℝ u (g x)‖ ≤ r →
      ∀ L : ℝ, 1 ≤ L →
      (∀ j ≤ n, ‖iteratedFDeriv ℝ j (fderiv ℝ u) (g x)‖ ≤ A*L^j) →
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fderiv ℝ g) x‖ ≤ B*L^k := by
  induction n with
  | zero =>
    refine ⟨max 1 (1/(1-r)),le_max_left _ _,?_⟩
    intro u g su sg iv x lo L hl _ k hk
    have h := inverse_differential_bound su sg iv x 0
    rw [range_zero,sum_empty,add_zero] at h
    have h' := h.trans (add_le_add_right (mul_le_mul_of_nonneg_right lo (norm_nonneg _)) 1)
    rw [show k=0 by omega,pow_zero,mul_one]
    exact le_trans ((le_div_iff₀ (by linarith : 0 < 1-r)).mpr (by linarith)) (le_max_right _ _)
  | succ n ih =>
    obtain ⟨B,b1,H⟩ := ih
    let C := (1 + tailCost (n+1) A B)/(1-r)
    refine ⟨max B C,b1.trans (le_max_left _ _),?_⟩
    intro u g su sg iv x lo L hl S k hk
    have l0 : 0 ≤ L := zero_le_one.trans hl
    have b0 : 0 ≤ B := zero_le_one.trans b1
    have G := H u g su sg iv x lo L hl (fun j hj => S j (by omega))
    by_cases lt : k ≤ n
    · exact (G k lt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg l0 _))
    have ek : k = n+1 := by omega
    subst k
    have h := inverse_differential_bound su sg iv x (n+1)
    let d := fun i => ((Nat.choose (n+1) (i+1) : ℕ) : ℝ) *
      ‖iteratedFDeriv ℝ (i+1) (fderiv ℝ u ∘ g) x‖ *
      ‖iteratedFDeriv ℝ (n+1-(i+1)) (fderiv ℝ g) x‖
    have Z : (∑ i ∈ range (n+1), d i) ≤ tailCost (n+1) A B * L^(n+1) := by
      rw [tailCost,sum_mul]
      apply sum_le_sum
      intro i hi
      have ii := mem_range.mp hi
      have chain := actual_balanced_faa_di_bruno g (fderiv ℝ u) sg
        (su.fderiv_right (by simp)) (i+1) x A B 1 L ha b1 le_rfl hl
        (by intro j hj; simpa only [one_pow,mul_one] using S j (by omega))
        (by
          intro j hj jj
          have s := G (j-1) (by omega)
          rw [norm_iteratedFDeriv_fderiv, Nat.sub_add_cancel hj] at s
          simpa only [one_pow,mul_one] using s)
      simp only [one_pow,mul_one] at chain
      unfold d
      refine (mul_le_mul (mul_le_mul_of_nonneg_left chain (by positivity))
        (G (n+1-(i+1)) (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_
      have e : L^(n+1) = L^(i+1)*L^(n+1-(i+1)) := by
        rw [←pow_add, Nat.add_sub_of_le (by omega : i+1 ≤ n+1)]
      rw [e]; ring
    have H₁ := h.trans (add_le_add (add_le_add_right Z 1)
      (mul_le_mul_of_nonneg_right lo (norm_nonneg _)))
    exact (solve_linear _ _ _ _ hr (one_le_pow₀ hl) H₁).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ C) (by positivity))

end SAQG.Sections.Gravity.Smooth9
#print axioms SAQG.Sections.Gravity.Smooth9.inverse_differential_bound
#print axioms SAQG.Sections.Gravity.Smooth9.inverse_scaled
