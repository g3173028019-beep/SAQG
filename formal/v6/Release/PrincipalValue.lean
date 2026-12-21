import Release.Boundary
import Mathlib.Tactic

/-! At a locally Lipschitz fixed-energy density, the real partner of
the lower-lip Stieltjes boundary is the genuine symmetric principal
value. We make no unsubtracted/log-dispersion assertion. -/
namespace SAQG.Release.PrincipalValue
open MeasureTheory Set Filter Complex
open scoped Topology

def window (s r : ℝ) : Set ℝ := {y | |y-s| < r}
def outside (s δ : ℝ) : Set ℝ := {y | δ < |y-s|}

private theorem window_measurable (s r : ℝ) : MeasurableSet (window s r) := by
  exact measurableSet_lt (by fun_prop : Measurable (fun y : ℝ => |y-s|)) measurable_const

private theorem outside_measurable (s δ : ℝ) : MeasurableSet (outside s δ) := by
  exact measurableSet_lt measurable_const (by fun_prop : Measurable (fun y : ℝ => |y-s|))

noncomputable def constantCore (s r c : ℝ) : ℝ → ℝ :=
  (window s r).indicator (fun _ => c)

noncomputable def remainder (f : ℝ → ℝ) (s r y : ℝ) : ℝ :=
  (f y - constantCore s r (f s) y)/(y-s)

noncomputable def principalValue (f : ℝ → ℝ) (s r : ℝ) : ℝ :=
  ∫ y : ℝ, remainder f s r y

noncomputable def realKernel (s ε y : ℝ) : ℝ := (y-s)/((y-s)^2+ε^2)

private theorem core_measurable (s r c : ℝ) : Measurable (constantCore s r c) :=
  measurable_const.indicator (window_measurable s r)

private theorem window_integrable_constant (s r L : ℝ) :
    Integrable (constantCore s r L) := by
  apply (integrable_indicator_iff (window_measurable s r)).mpr
  apply (integrableOn_const (C := L) (s := Icc (s-r) (s+r)) (by simp)).mono_set
  intro y hy
  have hh := abs_lt.mp (show |y-s| < r from hy)
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

private theorem far_bound (f : ℝ → ℝ) (s r y : ℝ) (hr : 0 < r) (hy : r ≤ |y-s|) :
    |f y/(y-s)| ≤ (1+(1+|s|)/r) * |f y/(1+|y|)| := by
  have hys := hr.trans_le hy
  have h1y : 0 < 1+|y| := by positivity
  have ht : |y| ≤ |y-s|+|s| := by
    simpa only [sub_add_cancel] using abs_add_le (y-s) s
  have hC : 1+|y| ≤ (1+(1+|s|)/r)*|y-s| := by
    have hrat : 1 ≤ |y-s|/r := (le_div_iff₀ hr).2 (by simpa)
    have hmul := mul_le_mul_of_nonneg_left hrat (show 0 ≤ 1+|s| by positivity)
    calc 1+|y| ≤ |y-s|+(1+|s|) := by linarith
         _ ≤ |y-s|+(1+|s|)*(|y-s|/r) := by linarith
         _ = _ := by ring
  rw [abs_div, abs_div, abs_of_pos h1y]
  apply (div_le_iff₀ hys).2
  calc |f y| = (|f y|/(1+|y|))*(1+|y|) := by field_simp [h1y.ne']
     _ ≤ (|f y|/(1+|y|))*((1+(1+|s|)/r)*|y-s|) :=
       mul_le_mul_of_nonneg_left hC (by positivity)
     _ = _ := by ring

/-- Subtract the value at the pole only on a symmetric finite interval.
The weak point-centered Lipschitz bound alone removes its singularity;
the existing weighted moment controls the unchanged tails. -/
theorem remainder_integrable (f : ℝ → ℝ) (s r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (hf : Measurable f) (hlip : ∀ y, |y-s| < r → |f y-f s| ≤ L*|y-s|)
    (hweight : Integrable (fun y : ℝ => f y/(1+|y|))) :
    Integrable (remainder f s r) := by
  let C := 1+(1+|s|)/r
  refine ((window_integrable_constant s r L).add (hweight.norm.const_mul C)).mono' ?_ ?_
  · exact ((hf.sub (core_measurable s r (f s))).div (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    change ‖remainder f s r y‖ ≤ constantCore s r L y + C * ‖f y/(1+|y|)‖
    by_cases hy : |y-s| < r
    · have hcore (c : ℝ) : constantCore s r c y = c :=
        indicator_of_mem (show y ∈ window s r from hy) _
      rw [remainder, hcore, hcore]
      apply le_add_of_le_of_nonneg _ (by dsimp [C]; positivity)
      by_cases h : y-s = 0
      · simp [h, hL]
      · rw [Real.norm_eq_abs, abs_div]
        exact (div_le_iff₀ (abs_pos.mpr h)).2 (hlip y hy)
    · have hcore (c : ℝ) : constantCore s r c y = 0 :=
        indicator_of_notMem (show y ∉ window s r from hy) _
      rw [remainder, hcore, hcore, sub_zero, zero_add, Real.norm_eq_abs, Real.norm_eq_abs]
      exact far_bound f s r y hr (le_of_not_gt hy)

private theorem center_odd_zero (s : ℝ) (k : ℝ → ℝ) (hk : Function.Odd k) :
    (∫ y : ℝ, k (y-s)) = 0 := by
  rw [integral_sub_right_eq_self]
  have hn : (∫ x : ℝ, k (-x)) = ∫ x : ℝ, k x := by rw [integral_neg_eq_self]
  rw [show (fun x : ℝ => k (-x)) = (fun x : ℝ => -(k x)) from funext hk,
    integral_neg] at hn
  linarith

private theorem realKernel_noncenter (s ε y : ℝ) (hy : y-s ≠ 0) :
    |realKernel s ε y| ≤ |y-s|⁻¹ := by
  have hx : 0 < |y-s| := abs_pos.mpr hy
  have hden : 0 < (y-s)^2+ε^2 := by positivity
  rw [realKernel, abs_div, abs_of_pos hden, ← one_div]
  rw [div_le_div_iff₀ hden hx, one_mul, ← pow_two, sq_abs]
  linarith [sq_nonneg ε]

private theorem real_remainder_bound (f : ℝ → ℝ) (s r ε y : ℝ) :
    ‖(f y - constantCore s r (f s) y) * realKernel s ε y‖ ≤
      ‖remainder f s r y‖ := by
  by_cases hy : y-s = 0
  · simp [realKernel, remainder, hy]
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, remainder, abs_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (realKernel_noncenter s ε y hy) (abs_nonneg _)

private theorem kernel_zero (s y : ℝ) : realKernel s 0 y = (y-s)⁻¹ := by
  by_cases hy : y-s = 0
  · simp [realKernel, hy]
  · simp only [realKernel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    field_simp [hy]

private theorem real_remainder_limit (f : ℝ → ℝ) (s r y : ℝ) :
    Tendsto (fun ε : ℝ => (f y - constantCore s r (f s) y) * realKernel s ε y)
      (𝓝[>] (0:ℝ)) (𝓝 (remainder f s r y)) := by
  by_cases hy : y-s = 0
  · simp [remainder, realKernel, hy]
  · have h : ContinuousAt (realKernel s · y) 0 := by
      have hc : ContinuousAt (fun ε : ℝ => (y-s)^2+ε^2) 0 := by fun_prop
      have hden : (fun ε : ℝ => (y-s)^2+ε^2) 0 ≠ 0 := by
        change (y-s)^2+(0:ℝ)^2 ≠ 0
        rw [zero_pow (by norm_num), add_zero]
        exact pow_ne_zero 2 hy
      exact (continuousAt_const : ContinuousAt (fun _ : ℝ => y-s) 0).div hc hden
    have ht : ContinuousWithinAt (fun ε : ℝ =>
        (f y - constantCore s r (f s) y) * realKernel s ε y) (Ioi 0) 0 :=
      (h.const_mul _).continuousWithinAt
    simpa only [ContinuousWithinAt, kernel_zero, remainder, div_eq_mul_inv] using ht

private theorem stieltjes_re_point (f : ℝ → ℝ) (s ε y : ℝ) :
    ((f y:ℂ)/Boundary.denominator s ε y).re = f y*realKernel s ε y := by
  simp [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.normSq_apply,
    Boundary.denominator, Complex.mul_im, realKernel, pow_two]

private theorem constant_real_zero (s r c ε : ℝ) :
    (∫ y : ℝ, constantCore s r c y * realKernel s ε y) = 0 := by
  let k := fun x : ℝ => if |x| < r then c*(x/(x^2+ε^2)) else 0
  have hk : Function.Odd k := by
    intro x
    by_cases hx : |x| < r
    · simp [k, abs_neg, hx, neg_div, mul_neg]
    · simp [k, abs_neg, hx]
  rw [← center_odd_zero s k hk]
  exact integral_congr_ae (ae_of_all _ fun y => by
    by_cases hy : |y-s| < r
    · simp [constantCore, window, realKernel, k, hy]
    · simp [constantCore, window, realKernel, k, hy])

/-- The real part of the actual lower-lip Bochner transform, under the
stated weighted tail and local regularity, converges to the centered
principal-value candidate. The sign is the sign of (y−s). -/
theorem stieltjes_re_tendsto (f : ℝ → ℝ) (s r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (hf : Measurable f) (hlip : ∀ y, |y-s| < r → |f y-f s| ≤ L*|y-s|)
    (hweight : Integrable (fun y : ℝ => f y/(1+|y|))) :
    Tendsto (fun ε : ℝ => (Boundary.stieltjes f s ε).re) (𝓝[>] (0:ℝ))
      (𝓝 (principalValue f s r)) := by
  let g := fun ε y : ℝ => (f y - constantCore s r (f s) y)*realKernel s ε y
  have hi := remainder_integrable f s r L hr hL hf hlip hweight
  have hm (ε : ℝ) : Measurable (g ε) :=
    (hf.sub (core_measurable s r (f s))).mul (by unfold realKernel; fun_prop)
  have hgi (ε : ℝ) : Integrable (g ε) :=
    hi.norm.mono' (hm ε).aestronglyMeasurable (Eventually.of_forall (real_remainder_bound f s r ε))
  have hd : Tendsto (fun ε : ℝ => ∫ y : ℝ, g ε y) (𝓝[>] (0:ℝ))
      (𝓝 (principalValue f s r)) :=
    tendsto_integral_filter_of_dominated_convergence (fun y => ‖remainder f s r y‖)
      (.of_forall (fun ε => (hm ε).aestronglyMeasurable))
      (.of_forall (fun ε => ae_of_all _ (real_remainder_bound f s r ε))) hi.norm
      (ae_of_all _ (real_remainder_limit f s r))
  apply hd.congr'
  filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin] with ε he
  have hcomp := Boundary.resolvent_integrable f s ε he hf hweight
  have hfK : Integrable (fun y : ℝ => f y*realKernel s ε y) :=
    (Complex.reCLM.integrable_comp hcomp).congr (ae_of_all _ (stieltjes_re_point f s ε))
  have hcK : Integrable (fun y : ℝ => constantCore s r (f s) y*realKernel s ε y) :=
    (hfK.sub (hgi ε)).congr (ae_of_all _ fun y => by dsimp [g]; ring)
  unfold Boundary.stieltjes
  have hre := Complex.reCLM.integral_comp_comm hcomp
  simp only [Complex.reCLM_apply] at hre
  rw [← hre]
  have heq : (fun y : ℝ => f y*realKernel s ε y) =
      fun y => g ε y + constantCore s r (f s) y*realKernel s ε y :=
    funext (fun y => by dsimp [g]; ring)
  calc ∫ y : ℝ, g ε y = ∫ y : ℝ, f y*realKernel s ε y := by
         rw [heq, integral_add (hgi ε) hcK, constant_real_zero, add_zero]
     _ = ∫ y : ℝ, ((f y:ℂ)/Boundary.denominator s ε y).re :=
         integral_congr_ae (ae_of_all _ fun y => (stieltjes_re_point f s ε y).symm)

#print axioms remainder_integrable
#print axioms stieltjes_re_tendsto
private theorem excised_integrable (f : ℝ → ℝ) (s δ : ℝ) (hδ : 0 < δ)
    (hf : Measurable f) (hweight : Integrable (fun y : ℝ => f y/(1+|y|))) :
    Integrable ((outside s δ).indicator (fun y => f y/(y-s))) := by
  let C := 1+(1+|s|)/δ
  refine (hweight.norm.const_mul C).mono'
    (((hf.div (by fun_prop)).indicator (outside_measurable s δ)).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun y => ?_
  change ‖(outside s δ).indicator (fun t => f t/(t-s)) y‖ ≤ C * ‖f y/(1+|y|)‖
  by_cases hy : y ∈ outside s δ
  · rw [indicator_of_mem hy, Real.norm_eq_abs, Real.norm_eq_abs]
    exact far_bound f s δ y hδ (le_of_lt hy)
  · rw [indicator_of_notMem hy, norm_zero]
    dsimp [C]
    positivity

private theorem constant_punctured_zero (s r c δ : ℝ) :
    (∫ y : ℝ, (outside s δ).indicator (fun y => constantCore s r c y/(y-s)) y) = 0 := by
  let k := fun x : ℝ => if δ < |x| ∧ |x| < r then c/x else 0
  have hk : Function.Odd k := by
    intro x
    by_cases hx : δ < |x| ∧ |x| < r
    · simp [k, abs_neg, hx, div_neg]
    · simp [k, abs_neg, hx]
  rw [← center_odd_zero s k hk]
  exact integral_congr_ae (ae_of_all _ fun y => by
    by_cases hy : δ < |y-s|
    · by_cases hw : |y-s| < r <;> simp [outside, constantCore, window, k, hy, hw]
    · simp [outside, constantCore, window, k, hy])

/-- The ordinary symmetric exclusion integral has a limit. This identifies
the normalized function used in the lower-lip limit with the literal
Cauchy principal value, independent of the symmetric window radius. -/
theorem symmetric_principal_value (f : ℝ → ℝ) (s r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (hf : Measurable f) (hlip : ∀ y, |y-s| < r → |f y-f s| ≤ L*|y-s|)
    (hweight : Integrable (fun y : ℝ => f y/(1+|y|))) :
    Tendsto (fun δ : ℝ => ∫ y in outside s δ, f y/(y-s)) (𝓝[>] (0:ℝ))
      (𝓝 (principalValue f s r)) := by
  have hi := remainder_integrable f s r L hr hL hf hlip hweight
  let g := fun δ : ℝ => (outside s δ).indicator (remainder f s r)
  have hgi (δ : ℝ) : Integrable (g δ) := hi.indicator (outside_measurable s δ)
  have hD : Tendsto (fun δ : ℝ => ∫ y : ℝ, g δ y) (𝓝[>] (0:ℝ))
      (𝓝 (principalValue f s r)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖remainder f s r y‖)
    · exact .of_forall (fun δ => (hgi δ).aestronglyMeasurable)
    · exact .of_forall (fun δ => ae_of_all _ fun y => by
        by_cases hy : y ∈ outside s δ
        · simp [g, indicator_of_mem hy]
        · simp [g, indicator_of_notMem hy])
    · exact hi.norm
    · refine ae_of_all _ fun y => ?_
      by_cases hy : y-s = 0
      · simp [g, remainder, hy, indicator]
      · apply tendsto_const_nhds.congr'
        have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < |y-s| :=
          nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.mpr hy))
        exact hh.mono (fun δ hδ => (indicator_of_mem (show y ∈ outside s δ from hδ) _).symm)
  apply hD.congr'
  filter_upwards [show ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin] with δ hδ
  rw [← integral_indicator (outside_measurable s δ)]
  let G := (outside s δ).indicator (fun y => f y/(y-s))
  let C := (outside s δ).indicator (fun y => constantCore s r (f s) y/(y-s))
  have hsplit : G = fun y => g δ y + C y := by
    funext y
    by_cases hy : y ∈ outside s δ
    · simp only [G, C, g, indicator_of_mem hy, remainder]
      ring
    · simp [G, C, g, indicator_of_notMem hy]
  have hCI : Integrable C := by
    refine ((excised_integrable f s δ hδ hf hweight).sub (hgi δ)).congr (ae_of_all _ ?_)
    intro y
    change G y - g δ y = C y
    rw [hsplit]
    ring
  change (∫ y : ℝ, g δ y) = ∫ y : ℝ, G y
  rw [hsplit, integral_add (hgi δ) hCI, constant_punctured_zero, add_zero]

/-- Different admissible subtraction radii give the same principal value
by uniqueness of the limit of the same symmetric exclusion integrals. -/
theorem principal_value_radius_independent
    (f : ℝ → ℝ) (s r₁ r₂ L₁ L₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hf : Measurable f)
    (h₁ : ∀ y, |y-s| < r₁ → |f y-f s| ≤ L₁*|y-s|)
    (h₂ : ∀ y, |y-s| < r₂ → |f y-f s| ≤ L₂*|y-s|)
    (hw : Integrable (fun y : ℝ => f y/(1+|y|))) :
    principalValue f s r₁ = principalValue f s r₂ := by
  have : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique
    (symmetric_principal_value f s r₁ L₁ hr₁ hL₁ hf h₁ hw)
    (symmetric_principal_value f s r₂ L₂ hr₂ hL₂ hf h₂ hw)

private theorem local_continuity (f : ℝ → ℝ) (s r L : ℝ) (hr : 0 < r)
    (hlip : ∀ y, |y-s| < r → |f y-f s| ≤ L*|y-s|) : ContinuousAt f s := by
  apply continuousAt_of_locally_lipschitz hr L
  intro y hy
  simpa [Real.dist_eq] using hlip y (by simpa [Real.dist_eq] using hy)

/- The absolute Poisson ratio is bounded by 1/|y−s| away from
the pole, uniformly in ε, by |ε||y−s| ≤ (y−s)²+ε². -/
private theorem poisson_far_bound (s ε y : ℝ) (hy : y-s ≠ 0) :
    |Boundary.poisson s ε y| ≤ |y-s|⁻¹ := by
  have hx : 0 < |y-s| := abs_pos.mpr hy
  have hd : 0 < (y-s)^2+ε^2 := by positivity
  rw [Boundary.poisson, abs_div, abs_of_pos hd, ← one_div, div_le_div_iff₀ hd hx, one_mul]
  nlinarith [sq_nonneg (|ε|-|y-s|), sq_abs ε, sq_abs (y-s)]

/-- Only local boundedness is needed for the approximate identity. The
outer distribution may be unbounded as long as the same weighted moment
is finite. Local pointwise Lipschitz regularity suffices for both lips. -/
theorem stieltjes_im_tendsto_local (f : ℝ → ℝ) (s r L : ℝ)
    (hr : 0 < r) (hL : 0 ≤ L) (hf : Measurable f)
    (hlip : ∀ y, |y-s| < r → |f y-f s| ≤ L*|y-s|)
    (hw : Integrable (fun y : ℝ => f y/(1+|y|))) :
    Tendsto (fun ε : ℝ => (Boundary.stieltjes f s ε).im) (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi*f s)) := by
  let F := (window s r).indicator f
  have hs : s ∈ window s r := by simpa [window] using hr
  have hFs : F s = f s := indicator_of_mem hs _
  have hFW : Integrable (fun y : ℝ => F y/(1+|y|)) :=
    (hw.indicator (window_measurable s r)).congr (ae_of_all _ fun y => by
      by_cases hy : y ∈ window s r <;> simp [F, hy])
  have hFM : Measurable F := hf.indicator (window_measurable s r)
  have hFbound (y : ℝ) : |F y| ≤ L*r+|f s| := by
    by_cases hy : y ∈ window s r
    · rw [show F y = f y from indicator_of_mem hy _]
      calc |f y| = |(f y-f s)+f s| := by rw [sub_add_cancel]
        _ ≤ |f y-f s|+|f s| := abs_add_le _ _
        _ ≤ _ := by
          have hmul := mul_le_mul_of_nonneg_left (le_of_lt (show |y-s| < r from hy)) hL
          linarith [hlip y hy]
    · rw [show F y = 0 from indicator_of_notMem hy _, abs_zero]
      positivity
  have hFC : ContinuousAt F s := by
    apply local_continuity F s r L hr
    intro y hy
    rw [show F y = f y from indicator_of_mem (show y ∈ window s r from hy) _, hFs]
    exact hlip y hy
  have hN := Boundary.stieltjes_im_tendsto F s (L*r+|f s|) hFbound hFM hFC hFW
  rw [hFs] at hN
  let g := fun ε y : ℝ => (f y-F y)*Boundary.poisson s ε y
  let C := 1+(1+|s|)/r
  have hm (ε : ℝ) : Measurable (g ε) :=
    (hf.sub hFM).mul (by unfold Boundary.poisson; fun_prop)
  have hb (ε y : ℝ) : ‖g ε y‖ ≤ C*‖f y/(1+|y|)‖ := by
    by_cases hy : y ∈ window s r
    · have hF : F y = f y := indicator_of_mem hy _
      simp only [g, hF, sub_self, zero_mul, norm_zero]
      dsimp [C]
      positivity
    · have hF : F y = 0 := indicator_of_notMem hy _
      have hfar : r ≤ |y-s| := le_of_not_gt hy
      have hne : y-s ≠ 0 := abs_pos.mp (hr.trans_le hfar)
      have hk := mul_le_mul_of_nonneg_left (poisson_far_bound s ε y hne) (abs_nonneg (f y))
      rw [show g ε y = f y*Boundary.poisson s ε y by simp [g, hF],
        Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      calc |f y| * |Boundary.poisson s ε y| ≤ |f y| * |y-s|⁻¹ := hk
        _ = |f y/(y-s)| := by rw [abs_div, div_eq_mul_inv]
        _ ≤ _ := far_bound f s r y hr hfar
  have hg : Tendsto (fun ε : ℝ => ∫ y : ℝ, g ε y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    suffices hzero : Tendsto (fun ε : ℝ => ∫ y : ℝ, g ε y) (𝓝[>] (0:ℝ))
        (𝓝 (∫ _ : ℝ, (0:ℝ))) by simpa using hzero
    apply tendsto_integral_filter_of_dominated_convergence (fun y => C*‖f y/(1+|y|)‖)
      (.of_forall (fun ε => (hm ε).aestronglyMeasurable))
      (.of_forall (fun ε => ae_of_all _ (hb ε))) (hw.norm.const_mul C)
    refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ window s r
    · have hF : F y = f y := indicator_of_mem hy _
      simp [g, hF]
    · have hfar : r ≤ |y-s| := le_of_not_gt hy
      have hne : y-s ≠ 0 := abs_pos.mp (hr.trans_le hfar)
      have hc : ContinuousAt (fun ε : ℝ => (y-s)^2+ε^2) 0 := by fun_prop
      have hden : (fun ε : ℝ => (y-s)^2+ε^2) 0 ≠ 0 := by
        change (y-s)^2+(0:ℝ)^2 ≠ 0
        rw [zero_pow (by norm_num), add_zero]
        exact pow_ne_zero 2 hne
      have ht : ContinuousWithinAt (g · y) (Ioi 0) 0 :=
        (((continuousAt_id : ContinuousAt (fun ε : ℝ => ε) 0).div hc hden).const_mul
          (f y-F y)).continuousWithinAt
      simpa only [ContinuousWithinAt, g, Boundary.poisson, zero_div, mul_zero] using ht
  have whole := hN.add hg
  rw [add_zero] at whole
  apply whole.congr'
  filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin] with ε he
  have hC := Boundary.resolvent_integrable f s ε he hf hw
  have hCN := Boundary.resolvent_integrable F s ε he hFM hFW
  have hgi : Integrable (g ε) := (hw.norm.const_mul C).mono' (hm ε).aestronglyMeasurable
    (ae_of_all _ (hb ε))
  have imag (a : ℝ → ℝ) (y : ℝ) :
      ((a y:ℂ)/Boundary.denominator s ε y).im = a y*Boundary.poisson s ε y := by
    simp [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.normSq_apply,
      Boundary.denominator, Complex.mul_re, Boundary.poisson, pow_two]
  have Hini := Complex.imCLM.integral_comp_comm hCN
  have Hall := Complex.imCLM.integral_comp_comm hC
  simp only [Complex.imCLM_apply] at Hini Hall
  simp only [Boundary.stieltjes, ← Hini, ← Hall]
  have HNreal : Integrable (fun y => F y*Boundary.poisson s ε y) :=
    (Complex.imCLM.integrable_comp hCN).congr (ae_of_all _ (imag F))
  rw [show (∫ y : ℝ, ((F y:ℂ)/Boundary.denominator s ε y).im) =
      ∫ y : ℝ, F y*Boundary.poisson s ε y from integral_congr_ae (ae_of_all _ (imag F)),
    ← integral_add HNreal hgi]
  exact integral_congr_ae (ae_of_all _ fun y => by
    change F y * Boundary.poisson s ε y + g ε y =
      ((f y:ℂ)/Boundary.denominator s ε y).im
    rw [imag]
    dsimp [g]
    ring)

#print axioms stieltjes_im_tendsto_local

/-- Actual lower-lip Plemelj formula: the symmetric PV is the real part and
`+π f(s)` is the imaginary part for the paper's `y−s−i0` orientation. -/
theorem stieltjes_full_boundary (f : ℝ → ℝ) (s r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (hf : Measurable f)
    (hlip : ∀ y, |y-s| < r → |f y-f s| ≤ L*|y-s|)
    (hw : Integrable (fun y : ℝ => f y/(1+|y|))) :
    Tendsto (fun ε : ℝ => Boundary.stieltjes f s ε) (𝓝[>] (0:ℝ))
      (𝓝 ((principalValue f s r : ℂ) + (↑(Real.pi*f s):ℂ)*I)) := by
  have hre := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (stieltjes_re_tendsto f s r L hr hL hf hlip hw)
  have him := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (stieltjes_im_tendsto_local f s r L hr hL hf hlip hw)
  simpa only [Function.comp_apply, Complex.re_add_im] using hre.add (him.mul_const I)

/-- rev:released: the massless pole contributes its negative real boundary
value at strictly positive energy, whereas the massive pole produces PV
and the positive orientation of its absorptive density. -/
theorem released_full_boundary (n : ℝ → ℝ) (F s r L : ℝ)
    (hF : 0 < F) (hs : 0 < s) (hr : 0 < r) (hL : 0 ≤ L)
    (hn : Measurable n)
    (hlip : ∀ y, |y-s| < r → |n y-n s| ≤ L*|y-s|)
    (hw : Integrable (fun y : ℝ => n y/(1+|y|))) :
    Tendsto (fun ε : ℝ => ((F:ℂ)*Boundary.denominator s ε 0)⁻¹ + Boundary.stieltjes n s ε)
      (𝓝[>] (0:ℝ)) (𝓝 ((↑(principalValue n s r-(F*s)⁻¹):ℂ) + (↑(Real.pi*n s):ℂ)*I)) := by
  have h : ContinuousWithinAt (Boundary.denominator s · 0) (Ioi 0) 0 :=
    (show ContinuousAt (Boundary.denominator s · 0) 0 by
      unfold Boundary.denominator; fun_prop).continuousWithinAt
  have ht : Tendsto (Boundary.denominator s · 0) (𝓝[>] (0:ℝ)) (𝓝 (-(s:ℂ))) := by
    simpa [ContinuousWithinAt, Boundary.denominator] using h
  have hne : (F:ℂ) * -(s:ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hF.ne')
    (neg_ne_zero.mpr (by exact_mod_cast hs.ne'))
  have hh := ((ht.const_mul (F:ℂ)).inv₀ hne).add
    (stieltjes_full_boundary n s r L hr hL hn hlip hw)
  convert hh using 2
  push_cast
  rw [mul_neg, inv_neg]
  ring

#print axioms symmetric_principal_value
#print axioms principal_value_radius_independent
#print axioms stieltjes_full_boundary
#print axioms released_full_boundary

end SAQG.Release.PrincipalValue
