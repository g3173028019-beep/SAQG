import Gravity.ContinuumReal

/-! The symmetric-stencil variation inference is local to the physical
admissible parameter tube. In particular, the actual angle branch
need not have a smooth extension past a null degeneration. Values of
the approximating family are needed only on the same small interval. -/
namespace SAQG.Sections.Gravity
open Set Filter Topology SAQG.Gravity
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 950000

private def restrictRadius (r : ℝ) (f : ℝ→ℝ) (t : ℝ) : ℝ :=
  if |t|≤r then f t else 0

private theorem localPoly2 (f : ℝ → ℝ) (t : ℝ) (ht : t≠0)
    (smooth : ContDiffAt ℝ 3 f 0) :
    taylorWithinEval f 2 (uIcc 0 t) 0 t =
      f 0+iteratedDeriv 1 f 0*t + iteratedDeriv 2 f 0*t^2/2 := by
  have hu : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc (Ne.symm ht)
  have h0 : (0:ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have h1 := iteratedDerivWithin_eq_iteratedDeriv (n:=1) hu
    (smooth.of_le (by norm_num : (1 : WithTop ℕ∞)≤3)) h0
  have h2 := iteratedDerivWithin_eq_iteratedDeriv (n:=2) hu
    (smooth.of_le (by norm_num : (2 : WithTop ℕ∞)≤3)) h0
  change taylorWithinEval f ((0+1)+1) (uIcc 0 t) 0 t = _
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,h1,h2]
  simp only [zero_add,sub_zero,smul_eq_mul]
  norm_num
  ring

private theorem localThirdRem (f : ℝ → ℝ) (r C t : ℝ) (ht : t≠0)
    (htr : |t|≤r) (_hC : 0≤C) (smooth : ∀ v,|v|≤r→ContDiffAt ℝ 3 f v)
    (bound : ∀ v, |v|≤r → |iteratedDeriv 3 f v|≤C) :
    |f t-(f 0+iteratedDeriv 1 f 0*t+iteratedDeriv 2 f 0*t^2/2)| ≤ C*|t|^3/6 := by
  have hr₂ : 0≤r := (abs_nonneg t).trans htr
  have hSegment (v : ℝ) (hv : v∈uIcc 0 t) : |v|≤r := by
    rw [abs_le] at htr ⊢
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h] at hv
      exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
    · rw [uIcc_of_ge h] at hv
      exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hd' : ContDiffOn ℝ 3 f (uIcc 0 t) :=
    fun v hv => (smooth v (hSegment v hv)).contDiffWithinAt
  have hd : ContDiffOn ℝ ((2 : WithTop ℕ∞)+1) f (uIcc 0 t) := by
    convert hd' using 1
    decide
  obtain ⟨v,hv,hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) (Ne.symm ht) hd
  rw [←localPoly2 f t ht (smooth 0 (by simpa using hr₂)),hT]
  have hva : |v|≤r := hSegment v (uIoo_subset_uIcc_self hv)
  simp only [sub_zero,abs_div,abs_mul,abs_pow]
  norm_num
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bound v hva) (pow_nonneg (abs_nonneg t) 3)) (by norm_num)

theorem local_actual_second_difference (f : ℕ → ℝ → ℝ) (r C : ℝ) (hr : 0<r) (hC : 0≤C)
    (smooth : ∀ n v, |v|≤r → ContDiffAt ℝ 3 (f n) v)
    (bound : ∀ n t, |t|≤r → |iteratedDeriv 3 (f n) t|≤C) :
    uniformSecond (fun n => restrictRadius r (f n)) (fun n => iteratedDeriv 2 (f n) 0) := by
  apply uniform_of_cubic _ _ C r hC hr
  intro n d hd hrd
  have hp := localThirdRem (f n) r C d hd.ne' (by rwa [abs_of_pos hd]) hC (smooth n) (bound n)
  have hm := localThirdRem (f n) r C (-d) (by linarith) (by rwa [abs_neg,abs_of_pos hd]) hC (smooth n) (bound n)
  rw [abs_of_pos hd,abs_le] at hp
  rw [abs_neg,abs_of_pos hd,abs_le] at hm
  have k : 0≤C*(d*d*d) := mul_nonneg hC (mul_nonneg (mul_nonneg hd.le hd.le) hd.le)
  unfold close centered restrictRadius
  rw [ite_eq_left (show |d|≤r from by simpa [abs_of_pos hd] using hrd),
    ite_eq_left (show |-d|≤r from by simpa [abs_of_pos hd] using hrd),ite_eq_left (show |(0:ℝ)|≤r from by simpa using hr.le)]
  exact ⟨by nlinarith [hp.2,hm.2],by nlinarith [hp.1,hm.1]⟩

theorem local_actual_first_difference (f : ℕ → ℝ → ℝ) (r C : ℝ) (hr : 0<r) (hC : 0≤C)
    (smooth : ∀ n v, |v|≤r → ContDiffAt ℝ 3 (f n) v)
    (bound : ∀ n t, |t|≤r → |iteratedDeriv 3 (f n) t|≤C) :
    uniformFirst (fun n => restrictRadius r (f n)) (fun n => iteratedDeriv 1 (f n) 0) := by
  intro e he
  let R := min r (min 1 (e/(C+1)))
  have hcp : 0<C+1 := by linarith
  have hR : 0<R := by dsimp [R]; exact lt_min hr (lt_min one_pos (div_pos he hcp))
  have hRr : R≤r := min_le_left _ _
  have hR1 : R≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hRe : R≤e/(C+1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R,hR,?_⟩
  intro d hd hrd n
  have hr' : d≤r := hrd.trans hRr
  have h1 : d≤1 := hrd.trans hR1
  have ha : d*(C+1)≤e := (le_div_iff₀ hcp).mp (hrd.trans hRe)
  have hCd : C*d≤e := by linarith
  have hdd : d*d≤d := by
    have h := mul_le_mul_of_nonneg_right h1 hd.le
    simpa using h
  have hCb : C*(d*d)≤e := (mul_le_mul_of_nonneg_left hdd hC).trans hCd
  have hCe := mul_le_mul_of_nonneg_right hCb hd.le
  have hp := localThirdRem (f n) r C d hd.ne' (by rwa [abs_of_pos hd]) hC (smooth n) (bound n)
  have hm := localThirdRem (f n) r C (-d) (by linarith) (by rwa [abs_neg,abs_of_pos hd]) hC (smooth n) (bound n)
  rw [abs_of_pos hd,abs_le] at hp
  rw [abs_neg,abs_of_pos hd,abs_le] at hm
  unfold close restrictRadius
  dsimp only
  rw [ite_eq_left (show |d|≤r from by simpa [abs_of_pos hd] using hr'),
    ite_eq_left (show |-d|≤r from by simpa [abs_of_pos hd] using hr')]
  have he₀ := mul_nonneg he.le hd.le
  exact ⟨by nlinarith [hp.2,hm.1],by nlinarith [hp.1,hm.2]⟩

theorem local_actual_first_second_variations
    (f : ℕ→ℝ→ℝ) (bulk : ℝ→ℝ) (r C D : ℝ) (hr : 0<r) (hC : 0≤C) (hD : 0≤D)
    (valueLimit : ∀ t,|t|≤r→Tendsto (fun n => f n t) atTop (𝓝 (bulk t)))
    (meshSmooth : ∀ n t,|t|≤r→ContDiffAt ℝ 3 (f n) t)
    (bulkSmooth : ∀ t,|t|≤r→ContDiffAt ℝ 3 bulk t)
    (meshBound : ∀ n t,|t|≤r→|iteratedDeriv 3 (f n) t|≤C)
    (bulkBound : ∀ t,|t|≤r→|iteratedDeriv 3 bulk t|≤D) :
    Tendsto (fun n => iteratedDeriv 1 (f n) 0) atTop (𝓝 (iteratedDeriv 1 bulk 0)) ∧
    Tendsto (fun n => iteratedDeriv 2 (f n) 0) atTop (𝓝 (iteratedDeriv 2 bulk 0)) := by
  have hf (t : ℝ) : converges (fun n => restrictRadius r (f n) t) (restrictRadius r bulk t) := by
    apply (converges_tendsto _ _).mpr
    by_cases ht : |t|≤r
    · simpa only [restrictRadius,ite_eq_left ht] using valueLimit t ht
    · simp only [restrictRadius,ite_eq_right ht]
      exact tendsto_const_nhds
  constructor
  · apply (converges_tendsto _ _).mp (first_limit _ _ _ _ hf
      (local_actual_first_difference f r C hr hC meshSmooth meshBound)
      (local_actual_first_difference (fun _ => bulk) r D hr hD (fun _ => bulkSmooth) (fun _ => bulkBound)))
  · apply (converges_tendsto _ _).mp (hessian_limit _ _ _ _ hf
      (local_actual_second_difference f r C hr hC meshSmooth meshBound)
      (local_actual_second_difference (fun _ => bulk) r D hr hD (fun _ => bulkSmooth) (fun _ => bulkBound)))

#print axioms local_actual_first_second_variations
end
end SAQG.Sections.Gravity
