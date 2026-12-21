import Dynamics.Guide

noncomputable section
open Set Filter MeasureTheory
open scoped Interval Topology
namespace SAQG.Full.Dynamics

/-! Entire static log–gradient–Stieltjes equality post:stieltjes.
The measure comes from the same first-order body and loaded port, not
a fit to only the zero-frequency response. -/

private theorem gF_lower (P : Support ℝ) (delta L : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) (hL : 0 ≤ L) :
    L+delta ≤ guideF P L := by
  have H := compressedPort_bound P 0 L delta (by norm_num) hL hd hg
  have H1 : 0 < portResponse P L := by simpa [compressedPort] using H.1
  have H2 : portResponse P L ≤ (L+delta)⁻¹ := by simpa [compressedPort] using H.2
  have hi := inv_anti₀ H1 H2
  simpa [guideF_matches P L hL] using hi

private theorem gf_measurable (P : Support ℝ) : Measurable (guideF P) := by
  unfold guideF guideMom
  apply Measurable.inv
  have h : ∀ xs : List (Level ℝ), Measurable (fun (L : ℝ) =>
      total xs (fun j => portWeight P j * (L+j.mass^2)⁻¹^1)) := by
    intro xs; induction xs with
    | nil => exact measurable_const
    | cons x xs ih =>
      change Measurable (fun (L : ℝ) =>
        portWeight P x*(L+x.mass^2)⁻¹^1 + total xs (fun j => portWeight P j * (L+j.mass^2)⁻¹^1))
      fun_prop
  exact h P.levels

private theorem exposure_ae (a b : ℝ) :
    ∀ᵐ q ∂exposureMeasure a b, q.1 ∈ Ioc (0:ℝ) a ∧ q.2 ∈ Ioc (0:ℝ) b := by
  unfold exposureMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)

private theorem tail_Ioi_integrable (delta : ℝ) (hd : 0 < delta) :
    IntegrableOn (fun L : ℝ => ((L+delta)^2)⁻¹) (Ioi 0) := by
  let f := fun L : ℝ => (L^2)⁻¹
  have hm : (fun t : ℝ => t+delta) '' Ioi 0 = Ioi delta := by
    ext t; constructor
    · rintro ⟨x,hx,rfl⟩
      change delta < x+delta
      linarith [show 0 < x from hx]
    · intro ht
      exact ⟨t-delta,by change 0 < t-delta; linarith [show delta < t from ht],by ring⟩
  have hF := (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hd).congr_fun
    (g:=f) (fun t ht => by
      unfold f
      change t ^ (-2:ℝ) = (t^2)⁻¹
      rw [Real.rpow_neg (by linarith [show delta<t from ht]),Real.rpow_two]) measurableSet_Ioi
  have hD : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt (fun t : ℝ => t+delta) (1:ℝ) (Ioi 0) t :=
    fun t _ => by simpa using ((hasDerivAt_id t).add_const delta).hasDerivWithinAt
  have hInj : InjOn (fun t : ℝ => t+delta) (Ioi 0) := (add_left_injective delta).injOn
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hD hInj f).1 (hm.symm ▸ hF)
  simpa [f] using h

def guideRectKernel (P : Support ℝ) (x : ℝ) (q : (ℝ×ℝ)×ℝ) :=
  ((guideF P q.2+x+q.1.1+q.1.2)^2)⁻¹

private theorem integrable_guide_rect (P : Support ℝ) (x a b delta : ℝ)
    (hx : 0 ≤ x) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    Integrable (guideRectKernel P x)
      ((exposureMeasure a b).prod (volume.restrict (Ioi (0:ℝ)))) := by
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  have hm1 : Integrable (fun _ : ℝ×ℝ => (1:ℝ)) (exposureMeasure a b) := integrable_const _
  have hB := hm1.mul_prod (tail_Ioi_integrable delta hd)
  have hgf := gf_measurable P
  have hM : Measurable (guideRectKernel P x) := by unfold guideRectKernel; fun_prop
  refine hB.mono' hM.aestronglyMeasurable ?_
  have hs : MeasurableSet {q : (ℝ×ℝ)×ℝ | q.1.1 ∈ Ioc 0 a ∧ q.1.2 ∈ Ioc 0 b ∧ q.2 ∈ Ioi 0} := by
    have ha : MeasurableSet ((fun q : (ℝ×ℝ)×ℝ => q.1.1) ⁻¹' Ioc (0:ℝ) a) :=
      measurableSet_Ioc.preimage (by fun_prop)
    have hb : MeasurableSet ((fun q : (ℝ×ℝ)×ℝ => q.1.2) ⁻¹' Ioc (0:ℝ) b) :=
      measurableSet_Ioc.preimage (by fun_prop)
    have hr : MeasurableSet ((fun q : (ℝ×ℝ)×ℝ => q.2) ⁻¹' Ioi (0:ℝ)) :=
      measurableSet_Ioi.preimage measurable_snd
    exact ha.inter (hb.inter hr)
  have hAE := (Measure.ae_prod_iff_ae_ae hs (μ:=exposureMeasure a b)
    (ν:=volume.restrict (Ioi (0:ℝ)))).2 (by
      filter_upwards [exposure_ae a b] with r hr
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with L hL
      exact ⟨hr.1,hr.2,hL⟩)
  filter_upwards [hAE] with q hq
  have hL : 0 ≤ q.2 := le_of_lt hq.2.2
  have hY := gF_lower P delta q.2 hd hg hL
  have hy : 0 < q.2+delta := by positivity
  unfold guideRectKernel
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),one_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hy.le
    (by linarith [hq.1.1,hq.2.1.1]) 2)

theorem static_guide_full_stieltjes (P : Support ℝ) (x a b delta : ℝ) (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    8*Real.pi*guideWorkJ P x a b =
      ∫ r, ∫ y, (y+(x+r.1+r.2))⁻¹ ∂(guideCDF P delta hd hg).measure ∂exposureMeasure a b := by
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  unfold guideWorkJ
  rw [mul_div_cancel₀ _ (by positivity : 8*Real.pi ≠ 0)]
  have hI := integrable_guide_rect P x a b delta hx hd hg
  calc
    _ = ∫ L in Ioi (0:ℝ), ∫ r, guideRectKernel P x (r,L) ∂exposureMeasure a b := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with L hL
      have h0 : 0 ≤ L := le_of_lt hL
      let f : ℝ×ℝ → ℝ := fun r => guideRectKernel P x (r,L)
      have hfin : Integrable f (exposureMeasure a b) := by
        have hM : Measurable f := by
          change Measurable (fun r : ℝ×ℝ => ((guideF P L+x+r.1+r.2)^2)⁻¹)
          fun_prop
        refine (integrable_const (((L+delta)^2)⁻¹ : ℝ)).mono' hM.aestronglyMeasurable ?_
        filter_upwards [exposure_ae a b] with r hr
        have hC := gF_lower P delta L hd hg h0
        have hY : 0 < L+delta := by positivity
        unfold f guideRectKernel
        rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hY.le
          (by linarith [hr.1.1,hr.2.1]) 2)
      unfold exposureMeasure at *
      change _ = ∫ r, f r ∂_
      rw [integral_prod _ hfin]
      simp_rw [← intervalIntegral.integral_of_le ha, ← intervalIntegral.integral_of_le hb]
      rw [← pointwise_calibration P x a b L delta hb ha hx h0 hd hg]
      apply intervalIntegral.integral_congr
      intro u hu
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le ha] at hu
      rw [uIcc_of_le hb] at hv
      dsimp only [f, guideRectKernel]
      rw [compressedPort_inv P (x+u+v) L (by linarith [hu.1,hv.1]) h0, inv_pow,
        ← guideF_matches P L h0]
      ring_nf
    _ = ∫ r : ℝ × ℝ, (∫ L : ℝ in Ioi (0:ℝ), guideRectKernel P x (r,L)) ∂exposureMeasure a b :=
      (integral_prod_symm _ hI).symm.trans (integral_prod _ hI)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [exposure_ae a b] with r hr
      have hgap := gF_lower P delta 0 hd hg (by norm_num)
      have hc : 0 < guideF P 0+(x+r.1+r.2) := by linarith [hr.1.1,hr.2.1]
      have H := guide_stieltjes_transform P delta (x+r.1+r.2) hd hg hc
      rw [← H]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro L _
      unfold guideRectKernel
      ring_nf

#print axioms static_guide_full_stieltjes
end SAQG.Full.Dynamics
