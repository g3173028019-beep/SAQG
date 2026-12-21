import Release.PrincipalValue

/-! Local continuity of the fixed-radius symmetric principal value
as its central energy moves. The hypotheses keep the same genuine
weighted tail and a Lipschitz slab around the opening. -/
namespace SAQG.Release.MovingPrincipalValue
open SAQG.Release.PrincipalValue
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
set_option maxHeartbeats 750000

private theorem moving_far_bound (f : ℝ → ℝ) (r B s y : ℝ)
    (hr : 0 < r) (hy : r ≤ |y-s|) (hB : 0 ≤ B) (hs : |s| ≤ B) :
    |f y/(y-s)| ≤ (1+(1+B)/r)*|f y/(1+|y|)| := by
  have hys := hr.trans_le hy
  have h1y : 0 < 1+|y| := by positivity
  have ht : |y| ≤ |y-s|+B := (by
    simpa only [sub_add_cancel] using abs_add_le (y-s) s :
      |y| ≤ |y-s|+|s|).trans (add_le_add le_rfl hs)
  have hC : 1+|y| ≤ (1+(1+B)/r)*|y-s| := by
    have hp := mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).2
      (by simpa using hy : (1:ℝ)*r ≤ |y-s|)) (show 0 ≤ 1+B by positivity)
    calc
      1+|y| ≤ |y-s|+(1+B) := by linarith
      _ ≤ |y-s|+(1+B)*(|y-s|/r) := by linarith
      _ = _ := by ring
  rw [abs_div,abs_div,abs_of_pos h1y]
  apply (div_le_iff₀ hys).2
  calc
    |f y| = (|f y|/(1+|y|))*(1+|y|) := by field_simp [h1y.ne']
    _ ≤ (|f y|/(1+|y|))*((1+(1+B)/r)*|y-s|) :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    _ = _ := by ring

/-- For one fixed symmetric radius, the PV value is continuous at c
if the density is Lipschitz on the doubled slab. Weighted integrability
is needed only for the tails; the moving endpoints are null. -/
theorem principalValue_continuousAt (f : ℝ → ℝ) (c r : ℝ) (hr : 0 < r)
    (hf : Measurable f) (L : ℝ≥0)
    (hLip : LipschitzOnWith L f (Icc (c-2*r) (c+2*r)))
    (hTail : Integrable (fun y : ℝ => f y/(1+|y|))) :
    ContinuousAt (fun s => principalValue f s r) c := by
  let J := Icc (c-2*r) (c+2*r)
  let B := |c|+r
  let D := 1+(1+B)/r
  let g := fun y : ℝ => J.indicator (fun _ => (L:ℝ)) y + D*‖f y/(1+|y|)‖
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hClose : ∀ᶠ s in 𝓝 c, |s-c|<r := by
    filter_upwards [Metric.ball_mem_nhds c hr] with s hs
    simpa only [Metric.mem_ball,Real.dist_eq] using hs
  have hJ : J ∈ 𝓝 c := Icc_mem_nhds (by linarith) (by linarith)
  have hFc : ContinuousAt f c := (hLip.continuousOn c
    (show c ∈ J from ⟨by linarith,by linarith⟩)).continuousAt hJ
  have hG : Integrable g := by
    have hI : Integrable (J.indicator (fun _ : ℝ => (L:ℝ))) :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (C := (L:ℝ)) (s := J) (by unfold J; simp))
    exact hI.add (hTail.norm.const_mul D)
  have hM (s : ℝ) : Measurable (remainder f s r) := by
    have hW : MeasurableSet (window s r) :=
      measurableSet_lt (show Measurable (fun y : ℝ => |y-s|) by fun_prop) measurable_const
    unfold remainder constantCore
    exact (hf.sub (measurable_const.indicator hW)).div (by fun_prop)
  show Tendsto (fun s => ∫ y : ℝ, remainder f s r y) (𝓝 c)
    (𝓝 (∫ y : ℝ, remainder f c r y))
  refine tendsto_integral_filter_of_dominated_convergence g
    (.of_forall fun s => (hM s).aestronglyMeasurable) ?_ hG ?_
  · filter_upwards [hClose] with s hs
    exact ae_of_all _ fun y => by
      by_cases hy : y ∈ window s r
      · have hys : |y-s|<r := hy
        have hsl := abs_lt.mp hs
        have hyl := abs_lt.mp hys
        have hsj : s ∈ J := ⟨by linarith [hsl.1],by linarith [hsl.2]⟩
        have hyj : y ∈ J := ⟨by linarith [hsl.1,hyl.1],by linarith [hsl.2,hyl.2]⟩
        have hh := hLip.dist_le_mul y hyj s hsj
        rw [Real.dist_eq,Real.dist_eq] at hh
        have hl : |(f y-f s)/(y-s)| ≤ (L:ℝ) := by
          by_cases hn : y-s = 0
          · simp [hn]
          · rw [abs_div]
            exact (div_le_iff₀ (abs_pos.mpr hn)).mpr hh
        unfold remainder constantCore g
        rw [indicator_of_mem hy,indicator_of_mem hyj,Real.norm_eq_abs]
        exact hl.trans (le_add_of_nonneg_right (mul_nonneg hD (norm_nonneg _)))
      · have hfar : r ≤ |y-s| := le_of_not_gt hy
        have hBs : |s| ≤ B := by
          unfold B
          calc
            |s| = |(s-c)+c| := by rw [sub_add_cancel]
            _ ≤ |s-c|+|c| := abs_add_le _ _
            _ ≤ |c|+r := by linarith
        have hF := moving_far_bound f r B s y hr hfar hB hBs
        have hNN : 0 ≤ J.indicator (fun _ => (L:ℝ)) y := by
          by_cases h : y ∈ J <;> simp [h]
        change ‖remainder f s r y‖ ≤ g y
        unfold remainder constantCore g
        rw [indicator_of_notMem hy,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs]
        exact hF.trans (le_add_of_nonneg_left hNN)
  · have hNe (a : ℝ) : ∀ᵐ y : ℝ ∂volume, y ≠ a := by
      simp [ae_iff]
    refine ((hNe c).and ((hNe (c-r)).and (hNe (c+r)))).mono ?_
    intro y hy
    obtain ⟨hY,hYl,hYr⟩ := hy
    have hn : |y-c| ≠ r := by
      intro h
      rcases le_or_gt 0 (y-c) with hP|hN
      · rw [abs_of_nonneg hP] at h
        exact hYr (by linarith)
      · rw [abs_of_neg hN] at h
        exact hYl (by linarith)
    have hDen : ContinuousAt (fun s : ℝ => y-s) c := by fun_prop
    have hA : ContinuousAt (fun s : ℝ => |y-s|) c := hDen.abs
    have hConst : ContinuousAt (fun _ : ℝ => f y) c := continuousAt_const
    by_cases hYw : |y-c|<r
    · have hh := hA.tendsto.eventually (gt_mem_nhds hYw)
      have hc := (hConst.sub hFc).div hDen (sub_ne_zero.mpr hY)
      change Tendsto (remainder f · r y) (𝓝 c) (𝓝 (remainder f c r y))
      have hC : y ∈ window c r := hYw
      have hCore : remainder f c r y = (f y-f c)/(y-c) := by
        simp only [remainder,constantCore,indicator_of_mem hC]
      rw [hCore]
      apply hc.tendsto.congr'
      filter_upwards [hh] with s hs
      have he : y ∈ window s r := hs
      simp only [remainder,constantCore,indicator_of_mem he,Pi.div_apply,Pi.sub_apply]
    · have hGT := (le_of_not_gt hYw).lt_of_ne hn.symm
      have hh := hA.tendsto.eventually (lt_mem_nhds hGT)
      have hc := hConst.div hDen (sub_ne_zero.mpr hY)
      change Tendsto (remainder f · r y) (𝓝 c) (𝓝 (remainder f c r y))
      have hC : y ∉ window c r := hYw
      have hCore : remainder f c r y = f y/(y-c) := by
        simp only [remainder,constantCore,indicator_of_notMem hC,sub_zero]
      rw [hCore]
      apply hc.tendsto.congr'
      filter_upwards [hh] with s hs
      have he : y ∉ window s r := not_lt_of_ge (show r < |y-s| from hs).le
      simp only [remainder,constantCore,indicator_of_notMem he,sub_zero,Pi.div_apply]

#print axioms principalValue_continuousAt

end
end SAQG.Release.MovingPrincipalValue
