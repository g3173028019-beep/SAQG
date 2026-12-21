import Release.Section33SignedRealControl
import Release.MovingPrincipalValue

/-! Genuine joint lower-lip real trace on approach from the half-plane:
moving center and collapsing height are both controlled. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Filter MeasureTheory Complex
open scoped Topology
namespace SAQG.Release.Section33
open SAQG.Release.LogDispersion SAQG.Release.PrincipalValue

private def regularPVRead (f : ℝ→ℝ) (r : ℝ) (z : ℂ) (y : ℝ) : ℝ :=
    remainder f (-z.re) r y * ((y+z.re)^2/((y+z.re)^2+z.im^2))

theorem signed_joint_real_boundary (f : ℝ→ℝ) (r s L : ℝ) (hr : 0<r) (hL : 0≤L)
    (hf : Measurable f) (hfc : ContinuousAt f s) (hi : Integrable f)
    (hslope : ∀ (t y : ℝ), |y-t|<r → |f y-f t|≤L*|y-t|) :
    Tendsto (fun z=>(signedComplexResolvent volume f z).re) (𝓝[Lower] (-(s:ℂ)))
      (𝓝 (principalValue f s r)) := by
  let l := 𝓝[Lower] (-(s:ℂ))
  let J := Icc (s-2*r) (s+2*r)
  let bd := fun y : ℝ=>J.indicator (fun _=>L) y+r⁻¹*|f y|
  have hW : Integrable (fun y : ℝ=>f y/(1+|y|)) := hi.abs.mono'
    (hf.div (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y=>by
      simp only [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0≤1+|y|)]
      exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg y)))
  have hTs : Tendsto (fun z : ℂ=> -z.re) l (𝓝 s) := by
    have C : Continuous (fun z : ℂ=> -z.re) := by fun_prop
    simpa [l] using (C.tendsto (-(s:ℂ))).mono_left (nhdsWithin_le_nhds (s := Lower))
  have hIm : Tendsto (fun z : ℂ=>z.im) l (𝓝 0) := by
    simpa [l] using (Complex.continuous_im.tendsto (-(s:ℂ))).mono_left
      (nhdsWithin_le_nhds (s := Lower))
  have hZ : ∀ᶠ z in l, z∈Lower := self_mem_nhdsWithin
  have hClose : ∀ᶠ z in l, |-z.re-s|<r := by
    have h : ∀ᶠ t : ℝ in 𝓝 s, |t-s|<r := by
      change {t : ℝ | |t-s|<r}∈𝓝 s
      simpa only [Metric.ball,mem_ofPred_eq,Real.dist_eq] using (Metric.ball_mem_nhds s hr)
    exact hTs.eventually h
  have bI : Integrable bd := by
    have K : Integrable (J.indicator (fun _=>L)) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    exact K.add (hi.abs.const_mul _)
  have rm (t : ℝ) : Measurable (fun y=>remainder f t r y) := by
    unfold remainder constantCore
    exact (hf.sub (measurable_const.indicator (measurableSet_lt (by fun_prop) measurable_const))).div (by fun_prop)
  have T : Tendsto (fun z=>∫ y : ℝ,regularPVRead f r z y) l
      (𝓝 (∫ y : ℝ,remainder f s r y)) := by
    refine tendsto_integral_filter_of_dominated_convergence bd
      (.of_forall fun z=>((rm (-z.re)).mul (by fun_prop)).aestronglyMeasurable) ?_ bI ?_
    · filter_upwards [hClose] with z hN
      exact ae_of_all _ (fun y => by
        let t := -z.re
        have eq : y+z.re=y-t := by unfold t; ring
        have att : 0≤(y+z.re)^2/((y+z.re)^2+z.im^2) ∧
            (y+z.re)^2/((y+z.re)^2+z.im^2)≤1 :=
          ⟨by positivity,div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)⟩
        have H : |remainder f t r y|≤bd y := by
          by_cases hy : y∈window t r
          · have yl := abs_lt.mp (show |y-t|<r from hy)
            have hN' := abs_lt.mp (show |t-s|<r from hN)
            have withJ : y∈J := ⟨by linarith [hN'.1,yl.1],by linarith [hN'.2,yl.2]⟩
            unfold bd
            rw [remainder,constantCore,indicator_of_mem hy,indicator_of_mem withJ]
            refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
            by_cases hy0 : y=t
            · simp [hy0,hL]
            · rw [abs_div]
              exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hy0))).2 (hslope t y hy)
          · rw [remainder,constantCore,indicator_of_notMem hy,sub_zero,abs_div]
            have H : |f y|/|y-t|≤r⁻¹*|f y| := by
              rw [div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_right (inv_anti₀ hr (le_of_not_gt hy)) (abs_nonneg _)
            have i0 : 0≤J.indicator (fun _=>L) y := by
              by_cases x : y∈J <;> simp [x,hL]
            exact H.trans (le_add_of_nonneg_left i0)
        change ‖remainder f t r y * ((y+z.re)^2/((y+z.re)^2+z.im^2))‖≤bd y
        simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg att.1] using
          (mul_le_of_le_one_right (abs_nonneg (remainder f t r y)) att.2).trans H)
    · have hNe (c : ℝ) : ∀ᵐ y : ℝ ∂volume, y≠c := by simp [ae_iff]
      refine ((hNe s).and ((hNe (s-r)).and (hNe (s+r)))).mono ?_
      intro y hy
      obtain ⟨hY,hYl,hYr⟩ := hy
      have hy0 : y-s≠0 := sub_ne_zero.mpr hY
      have hneq : |y-s|≠r := by
        intro E
        rcases le_or_gt 0 (y-s) with h|h
        · rw [abs_of_nonneg h] at E
          apply hYr
          linarith
        · rw [abs_of_neg h] at E
          apply hYl
          linarith
      have D : Tendsto (fun z : ℂ=>y-(-z.re)) l (𝓝 (y-s)) := tendsto_const_nhds.sub hTs
      have A : Tendsto (fun z : ℂ=> (y+z.re)^2/((y+z.re)^2+z.im^2)) l (𝓝 1) := by
        have N : Tendsto (fun z : ℂ=>(y+z.re)^2) l (𝓝 ((y-s)^2)) :=
          (D.pow 2).congr (fun z=>by ring)
        have V := N.div (N.add (hIm.pow 2)) (show (y-s)^2+0^2≠0 by rw [zero_pow (by decide : (2:ℕ)≠0),add_zero]; exact pow_ne_zero 2 hy0)
        simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero,div_self (pow_ne_zero _ hy0)] at V
        exact V.congr (fun _=>rfl)
      have TR : Tendsto (fun z => remainder f (-z.re) r y) l (𝓝 (remainder f s r y)) := by
        by_cases Y : y∈window s r
        · have ev : ∀ᶠ z in l,y∈window (-z.re) r := D.abs.eventually (gt_mem_nhds Y)
          rw [remainder,constantCore,indicator_of_mem Y]
          refine ((tendsto_const_nhds.sub (hfc.tendsto.comp hTs)).div D hy0).congr' ?_
          filter_upwards [ev] with z hz
          simp only [remainder,constantCore,indicator_of_mem hz,Pi.div_apply,Function.comp_apply]
        · have Y' : r < |y-s| := (le_of_not_gt Y).lt_of_ne hneq.symm
          have ev : ∀ᶠ z in l,y∉window (-z.re) r :=
            (D.abs.eventually (lt_mem_nhds Y')).mono (fun _ hx=>not_lt_of_ge hx.le)
          rw [remainder,constantCore,indicator_of_notMem Y,sub_zero]
          refine (tendsto_const_nhds.div D hy0).congr' ?_
          filter_upwards [ev] with z hz
          simp only [remainder,constantCore,indicator_of_notMem hz,sub_zero,Pi.div_apply]
      simpa only [regularPVRead,mul_one] using TR.mul A
  refine T.congr' ?_
  filter_upwards [hZ] with z hz
  rw [signed_real_regularized_exact f hf r hW z hz]
  refine integral_congr_ae (ae_of_all _ fun y=>?_ )
  change remainder f (-z.re) r y*((y+z.re)^2/((y+z.re)^2+z.im^2)) =
    (f y-constantCore (-z.re) r (f (-z.re)) y)*realKernel (-z.re) (-z.im) y
  simp only [remainder,realKernel,sub_neg_eq_add,neg_sq]
  by_cases hy : y+z.re=0
  · simp [hy]
  · field_simp [hy]

#print axioms signed_joint_real_boundary
end SAQG.Release.Section33
