import Gravity.ContinuumReal

/-! The actual derivative controls from the original §8 history are
local to a fixed parameter interval. True compact centered stencils
pass to the weak limit without smoothness/metric choices outside it. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Topology SAQG.Gravity
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1200000

/-- Order-two Taylor polynomial evaluated on the segment from 0 to t. -/
private theorem localStencilPoly (f : ℝ → ℝ) (t : ℝ) (ht : t≠0)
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

private theorem localStencilRemainder (f : ℝ → ℝ) (r C t : ℝ) (ht : t≠0)
    (htr : |t|≤r) (_hC : 0≤C) (smooth : ∀ v,|v|≤r→ContDiffAt ℝ 3 f v)
    (bound : ∀ v, |v|≤r → |iteratedDeriv 3 f v|≤C) :
    |f t-(f 0+iteratedDeriv 1 f 0*t+iteratedDeriv 2 f 0*t^2/2)| ≤ C*|t|^3/6 := by
  have hd : ContDiffOn ℝ ((2 : WithTop ℕ∞)+1) f (uIcc 0 t) := by
    intro x hx
    have hxr : |x|≤r := by
      rw [abs_le] at htr ⊢
      rcases le_total 0 t with h | h
      · rw [uIcc_of_le h] at hx
        exact ⟨by linarith [hx.1],hx.2.trans htr.2⟩
      · rw [uIcc_of_ge h] at hx
        exact ⟨htr.1.trans hx.1,by linarith [hx.2]⟩
    exact (smooth x hxr).contDiffWithinAt
  obtain ⟨v,hv,hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) (Ne.symm ht) hd
  rw [←localStencilPoly f t ht (smooth 0 (by simpa using (abs_nonneg t).trans htr)),hT]
  have hv0 := uIoo_subset_uIcc_self hv
  have hva : |v| ≤ r := by
    rw [abs_le]
    have hr2 : 0≤r := (abs_nonneg t).trans htr
    rw [abs_le] at htr
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h] at hv0
      exact ⟨by linarith [hv0.1],by linarith [hv0.2]⟩
    · rw [uIcc_of_ge h] at hv0
      exact ⟨by linarith [hv0.1],by linarith [hv0.2]⟩
  simp only [sub_zero,abs_div,abs_mul,abs_pow]
  norm_num
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bound v hva) (pow_nonneg (abs_nonneg t) 3)) (by norm_num)

theorem original_mesh_local_second_stencil (f : ℕ → ℝ → ℝ) (r C : ℝ) (hr : 0<r) (hC : 0≤C)
    (smooth : ∀ n t, |t|≤r→ContDiffAt ℝ 3 (f n) t)
    (bound : ∀ n t, |t|≤r → |iteratedDeriv 3 (f n) t|≤C) :
    uniformSecond f (fun n => iteratedDeriv 2 (f n) 0) := by
  apply uniform_of_cubic _ _ C r hC hr
  intro n d hd hrd
  have hp := localStencilRemainder (f n) r C d hd.ne' (by rwa [abs_of_pos hd]) hC (smooth n) (bound n)
  have hm := localStencilRemainder (f n) r C (-d) (by linarith) (by rwa [abs_neg,abs_of_pos hd]) hC (smooth n) (bound n)
  rw [abs_of_pos hd,abs_le] at hp
  rw [abs_neg,abs_of_pos hd,abs_le] at hm
  have k : 0≤C*(d*d*d) := mul_nonneg hC (mul_nonneg (mul_nonneg hd.le hd.le) hd.le)
  unfold close centered
  exact ⟨by nlinarith [hp.2,hm.2],by nlinarith [hp.1,hm.1]⟩

theorem original_mesh_local_first_stencil (f : ℕ → ℝ → ℝ) (r C : ℝ) (hr : 0<r) (hC : 0≤C)
    (smooth : ∀ n t, |t|≤r→ContDiffAt ℝ 3 (f n) t)
    (bound : ∀ n t, |t|≤r → |iteratedDeriv 3 (f n) t|≤C) :
    uniformFirst f (fun n => iteratedDeriv 1 (f n) 0) := by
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
  have hp := localStencilRemainder (f n) r C d hd.ne' (by rwa [abs_of_pos hd]) hC (smooth n) (bound n)
  have hm := localStencilRemainder (f n) r C (-d) (by linarith) (by rwa [abs_neg,abs_of_pos hd]) hC (smooth n) (bound n)
  rw [abs_of_pos hd,abs_le] at hp
  rw [abs_neg,abs_of_pos hd,abs_le] at hm
  unfold close
  have he₀ := mul_nonneg he.le hd.le
  exact ⟨by nlinarith [hp.2,hm.1],by nlinarith [hp.1,hm.2]⟩


/-- Both original material-time limits on the same weakly convergent
history, using only one common symmetric interval. The depth-three
controls are independent of mesh index. -/
theorem original_weak_history_local_first_and_second
    (f : ℕ→ℝ→ℝ) (s : ℝ→ℝ) (r B C : ℝ) (hr : 0<r) (hB : 0≤B) (hC : 0≤C)
    (weak : ∀ t,|t|≤r→Tendsto (fun n=>f n t) atTop (𝓝 (s t)))
    (mesh : ∀ n t,|t|≤r→ContDiffAt ℝ 3 (f n) t ∧ |iteratedDeriv 3 (f n) t|≤B)
    (bulk : ∀ t,|t|≤r→ContDiffAt ℝ 3 s t ∧ |iteratedDeriv 3 s t|≤C) :
    Tendsto (fun n=>iteratedDeriv 1 (f n) 0) atTop (𝓝 (iteratedDeriv 1 s 0)) ∧
    Tendsto (fun n=>iteratedDeriv 2 (f n) 0) atTop (𝓝 (iteratedDeriv 2 s 0)) := by
  let F := fun n t=>if |t|≤r then f n t else 0
  let S := fun t=>if |t|≤r then s t else 0
  have weakCut (t : ℝ) : converges (fun n=>F n t) (S t) := by
    apply (SAQG.Sections.Gravity.converges_tendsto _ _).mpr
    by_cases h : |t|≤r
    · simpa only [F,S,h,ite_true] using weak t h
    · simp only [F,S,h,ite_false]
      exact tendsto_const_nhds
  have f₁ := original_mesh_local_first_stencil f r B hr hB
    (fun n t ht=>(mesh n t ht).1) (fun n t ht=>(mesh n t ht).2)
  have f₂ := original_mesh_local_second_stencil f r B hr hB
    (fun n t ht=>(mesh n t ht).1) (fun n t ht=>(mesh n t ht).2)
  have s₁ := original_mesh_local_first_stencil (fun _=>s) r C hr hC
    (fun _ t ht=>(bulk t ht).1) (fun _ t ht=>(bulk t ht).2)
  have s₂ := original_mesh_local_second_stencil (fun _=>s) r C hr hC
    (fun _ t ht=>(bulk t ht).1) (fun _ t ht=>(bulk t ht).2)
  have cutFirst (g : ℕ→ℝ→ℝ) (D : ℕ→ℝ) (J : uniformFirst g D) :
      uniformFirst (fun n t=>if |t|≤r then g n t else 0) D := by
    intro e he
    obtain ⟨R,hR,h⟩ := J e he
    refine ⟨min R r,lt_min hR hr,?_⟩
    intro d hd hrd n
    have P : |d|≤r := by rw [abs_of_pos hd]; exact hrd.trans (min_le_right _ _)
    simpa only [abs_neg,P,ite_true] using h d hd (hrd.trans (min_le_left _ _)) n
  have cutSecond (g : ℕ→ℝ→ℝ) (D : ℕ→ℝ) (J : uniformSecond g D) :
      uniformSecond (fun n t=>if |t|≤r then g n t else 0) D := by
    intro e he
    obtain ⟨R,hR,h⟩ := J e he
    refine ⟨min R r,lt_min hR hr,?_⟩
    intro d hd hrd n
    have P : |d|≤r := by rw [abs_of_pos hd]; exact hrd.trans (min_le_right _ _)
    simpa only [centered,abs_zero,hr.le,abs_neg,P,ite_true] using
      h d hd (hrd.trans (min_le_left _ _)) n
  refine ⟨(SAQG.Sections.Gravity.converges_tendsto _ _).mp
    (first_limit F S _ _ weakCut (cutFirst _ _ f₁) (cutFirst _ _ s₁)),
    (SAQG.Sections.Gravity.converges_tendsto _ _).mp
    (hessian_limit F S _ _ weakCut (cutSecond _ _ f₂) (cutSecond _ _ s₂))⟩

#print axioms original_mesh_local_first_stencil
#print axioms original_mesh_local_second_stencil
#print axioms original_weak_history_local_first_and_second
end
end SAQG.Sections.Gravity.ReggeInterpolation
