import Smooth9Tame

/-! §9. One-high-grade estimates for the genuine inverse in the torus model
and for composition with it, uniform over the indicated small chart.
The auxiliary frequency is eliminated in the final results. -/
noncomputable section
open Function UnitAddTorus Finset
open scoped BigOperators Topology ContDiff NNReal
namespace SAQG.Sections.Gravity.Smooth9
open SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable {d : ℕ}
local notation "I" => Fin (d+1)
local notation "T" => Torus I
local notation "X" => Plane I

theorem absorb_split (L A C : ℝ) (L0 : 0<L) (n j : ℕ)
    (H : C ≤ L^n*A) : L^j*A+(L^j/L^n)*C ≤ 2*A*L^j := by
  calc
    _ ≤ L^j*A+(L^j/L^n)*(L^n*A) :=
      add_le_add_right (mul_le_mul_of_nonneg_left H (by positivity)) _
    _ = _ := by field_simp [ne_of_gt L0]; ring

private theorem low_budget {r : ℝ≥0} (hr : r < 1) (u : I → C(T,ℂ))
    (b : ∀ i, 2*Real.pi*torusGrade 1 (u i) ≤ (r:ℝ)) :
    torusVectorBudget u 1 ≤ 1+Fintype.card I := by
  have h : (r:ℝ)<1 := by exact_mod_cast hr
  unfold torusVectorBudget
  apply add_le_add_right
  have k (i : I) : torusGrade 1 (u i) ≤ 1 := by
    have a : 0 ≤ torusGrade 1 (u i) := tsum_nonneg (torusGradeTerm_nonneg _ _)
    have e : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    exact (le_mul_of_one_le_left a e).trans ((b i).trans h.le)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s:=univ) fun i _ => k i)

private theorem scaled_input {u : P → I → C(T,ℂ)} (su : FamilySmooth u)
    {r : ℝ≥0} (hr : r < 1) (p : P) (b : ∀ i, 2*Real.pi*torusGrade 1 (u p i) ≤ (r:ℝ))
    (n : ℕ) (L : ℝ) (hl : 1 ≤ L)
    (vh : torusVectorBudget (u p) (1+n) ≤ L^n * torusVectorBudget (u p) 1)
    (x : X) (j : ℕ) (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (fderiv ℝ (fun y => displacement u (p,y))) x‖ ≤
      ((2*Real.pi)^(n+1)*(2*(1+Fintype.card I)) + 1)*L^j := by
  let V := fun y => displacement u (p,y)
  have sv : ContDiff ℝ ∞ V := (smooth_displacement su).comp (contDiff_const.prodMk contDiff_id)
  have R := fun i => actual_classical_torus_has_all_spectral_grades _ (smooth_slice su p i)
  have L0 : 0 < L := zero_lt_one.trans_le hl
  have W : torusVectorBudget (u p) (j+1) ≤ 2*(1+Fintype.card I)*L^j := by
    rw [Nat.add_comm j 1]
    exact (actual_torus_vector_budget_split (u p) R j n hj L hl).trans
      ((absorb_split L _ _ L0 n j vh).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (low_budget hr _ b)
          (by norm_num)) (by positivity)))
  have U := actual_shift_lift_smooth _ R
  have e : fderiv ℝ V = fderiv ℝ (shiftedLift (u p)) - (fun _ => ContinuousLinearMap.id ℝ X) := by
    funext z
    have t : (shiftedLift (u p)) = id + V := rfl
    rw [t,Pi.sub_apply,fderiv_add differentiableAt_id (sv.differentiable (by simp) _),
      fderiv_id,add_sub_cancel_left]
  have hu : ContDiff ℝ ∞ (fderiv ℝ (shiftedLift (u p))) := U.fderiv_right (by simp)
  have ci : ‖iteratedFDeriv ℝ j (fun _ : X => ContinuousLinearMap.id ℝ X) x‖ ≤ 1 := by
    by_cases h : j=0
    · rw [h,norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
    · rw [iteratedFDeriv_const_of_ne h]; simp
  change ‖iteratedFDeriv ℝ j (fderiv ℝ V) x‖ ≤ _
  rw [e,iteratedFDeriv_sub_apply (hu.of_le (by simp)).contDiffAt contDiffAt_const]
  apply (norm_sub_le _ _).trans
  rw [norm_iteratedFDeriv_fderiv,add_mul,one_mul]
  apply add_le_add _ (ci.trans (one_le_pow₀ hl))
  have q : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  refine (actual_shift_lift_derivative_bound _ R (j+1) (by omega) x).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ q (by omega)) W
    (zero_le_one.trans (torusVectorBudget_ge_one _ _)) (by positivity [Real.pi_pos])

theorem scaled_back (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (n : ℕ) (r : ℝ≥0) (hr : r < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (u : P → I → C(T,ℂ)), FamilySmooth u →
      Small (displacement u) → ∀ p, (∀ i, 2*Real.pi*torusGrade 1 (u p i) ≤ (r:ℝ)) →
      ∀ L : ℝ, 1 ≤ L → torusVectorBudget (u p) (1+n) ≤ L^n * torusVectorBudget (u p) 1 →
      ∀ x, ∀ j ≤ n, ‖iteratedFDeriv ℝ (j+1) (back u p) x‖ ≤ B*L^j := by
  obtain ⟨B,b1,H⟩ := inverse_scaled X r ((2*Real.pi)^(n+1)*(2*(1+Fintype.card I)) + 1)
    (by exact_mod_cast hr) (by positivity [Real.pi_pos]) n
  refine ⟨B,b1,?_⟩
  intro u su low p b L hl vh x j hj
  let V := fun y => displacement u (p,y)
  have sv : ContDiff ℝ ∞ V := (smooth_displacement su).comp (contDiff_const.prodMk contDiff_id)
  have sg : ContDiff ℝ ∞ (back u p) := (back_smooth su low).comp (contDiff_const.prodMk contDiff_id)
  have iv : ∀ y, back u p y + V (back u p y) = y := back_right low p
  rw [← norm_iteratedFDeriv_fderiv]
  exact H V (back u p) sv sg iv x (norm_fderiv_le_of_lipschitz ℝ
    (first_grade_lipschitz su p b)) L hl (scaled_input su hr p b n L hl vh _) j hj

theorem inverse_one_high_grade (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (n : ℕ) (r : ℝ≥0) (hr : r < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (u : P → I → C(T,ℂ)), FamilySmooth u →
      Small (displacement u) → ∀ p, (∀ i, 2*Real.pi*torusGrade 1 (u p i) ≤ (r:ℝ)) →
      ∀ x, ‖iteratedFDeriv ℝ (n+1) (back u p) x‖ ≤ B*torusVectorBudget (u p) (1+n) := by
  obtain ⟨B,b1,H⟩ := scaled_back (d:=d) P n r hr
  refine ⟨B,b1,?_⟩
  intro u su low p b x
  let V := torusVectorBudget (u p)
  have h1 : 1 ≤ V 1 := torusVectorBudget_ge_one _ _
  have h2 : 1 ≤ V (1+n) := torusVectorBudget_ge_one _ _
  have q : ∃ L : ℝ, 1 ≤ L ∧ V (1+n) ≤ L^n * V 1 ∧ L^n ≤ V (1+n) := by
    by_cases hn : n = 0
    · subst n
      exact ⟨1,le_rfl,by simp,by simpa using h1⟩
    obtain ⟨L,hl,e,v,_⟩ := actual_common_tame_frequency_scale (V 1) (V (1+n)) 1 1
      (zero_lt_one.trans_le h1) zero_lt_one n (Nat.pos_of_ne_zero hn)
    refine ⟨L,hl,v,?_⟩
    rw [e,div_one]
    exact max_le h2 (max_le (div_le_self (zero_le_one.trans h2) h1) h2)
  obtain ⟨L,hl,vh,j⟩ := q
  exact (H u su low p b L hl vh x n le_rfl).trans (mul_le_mul_of_nonneg_left j
    (zero_le_one.trans b1))

end SAQG.Sections.Gravity.Smooth9
#print axioms SAQG.Sections.Gravity.Smooth9.inverse_one_high_grade
