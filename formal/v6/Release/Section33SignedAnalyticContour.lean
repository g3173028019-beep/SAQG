import Release.Section33ImaginaryBoundaryUniqueness
import Release.Section33UnsubtractedUniqueness
import Release.ReleasedAnalyticIdentity
import Mathlib.Analysis.Complex.OpenMapping

/-! Analyticity and the actual lower-contour decay of integrable signed
Bochner resolvents. A holomorphic real-valued difference is constant
on this half-plane and is zero if both physical transforms decay. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
open Set Filter MeasureTheory Complex Metric
open scoped Topology
namespace SAQG.Release.Section33
open SAQG.Release.LogDispersion

private theorem signed_resolvent_norm_lower {y : ℝ} {z : ℂ} (hz : z∈Lower) :
    -z.im ≤ ‖(y:ℂ)+z‖ := by
  have hz0 : z.im<0 := hz
  simpa only [Complex.add_im,Complex.ofReal_im,zero_add,abs_of_neg hz0] using
    Complex.abs_im_le_norm ((y:ℂ)+z)

theorem signed_resolvent_integrable_nonreal (μ : Measure ℝ) (q : ℝ→ℝ) (hq : Integrable q μ)
    (z : ℂ) (hz : z∈Lower) :
    Integrable (fun y : ℝ=>(q y:ℂ)/((y:ℂ)+z)) μ := by
  refine (hq.norm.div_const (-z.im)).mono' ?_ ?_
  · simp only [div_eq_mul_inv]
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hq.aestronglyMeasurable).mul
      ((Complex.continuous_ofReal.measurable.add_const z).inv.aestronglyMeasurable)
  · exact ae_of_all _ fun y=>by
      rw [norm_div,Complex.norm_real]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (neg_pos.mpr hz) (signed_resolvent_norm_lower hz)

theorem signed_resolvent_differentiable_lower (μ : Measure ℝ) (q : ℝ→ℝ) (hq : Integrable q μ) :
    DifferentiableOn ℂ (signedComplexResolvent μ q) Lower := by
  intro z hz
  let R := -z.im/2
  let s := ball z R
  have R0 : 0<R := by have H : z.im<0 := hz; unfold R; linarith
  have hs : s∈𝓝 z := ball_mem_nhds _ R0
  have H (w : ℂ) (hw : w∈s) : R≤-w.im := by
    have Q : ‖w-z‖<R := by simpa only [s,mem_ball,dist_eq_norm] using hw
    have A := Complex.abs_im_le_norm (w-z)
    rw [Complex.sub_im,abs_le] at A
    unfold R at Q ⊢
    linarith [A.2]
  have hdom (w : ℂ) (hw : w∈s) (y : ℝ) : R≤‖(y:ℂ)+w‖ :=
    (H w hw).trans (signed_resolvent_norm_lower (show w.im<0 by linarith [H w hw]))
  have hne (w : ℂ) (hw : w∈s) (y : ℝ) : (y:ℂ)+w≠0 :=
    norm_pos_iff.mp (R0.trans_le (hdom w hw y))
  let A (w : ℂ) (y : ℝ) := (q y:ℂ)/((y:ℂ)+w)
  let D (w : ℂ) (y : ℝ) := -(q y:ℂ)/((y:ℂ)+w)^2
  have hAI (w : ℂ) (hw : w∈s) : Integrable (A w) μ :=
    signed_resolvent_integrable_nonreal μ q hq w (show w.im<0 by linarith [H w hw])
  have hDm : AEStronglyMeasurable (D z) μ := by
    unfold D
    simp only [div_eq_mul_inv]
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hq.aestronglyMeasurable).neg.mul
      (((Complex.continuous_ofReal.measurable.add_const z).pow_const 2).inv.aestronglyMeasurable)
  have bound : ∀ᵐ y ∂μ, ∀ w∈s, ‖D w y‖≤‖q y‖/R^2 := by
    exact ae_of_all _ fun y w hw=>by
      unfold D
      rw [norm_div,norm_neg,Complex.norm_real,norm_pow]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos R0)
        (pow_le_pow_left₀ R0.le (hdom w hw y) 2)
  have der : ∀ᵐ y ∂μ, ∀ w∈s, HasDerivAt (fun v=>A v y) (D w y) w := by
    exact ae_of_all _ fun y w hw=>by
      have c := hasDerivAt_const w (q y:ℂ)
      have add := (hasDerivAt_id w).const_add (y:ℂ)
      change HasDerivAt ((fun _ : ℂ=>(q y:ℂ)) / (fun v : ℂ=>(y:ℂ)+v))
        (-(q y:ℂ)/((y:ℂ)+w)^2) w
      simpa only [zero_mul,one_mul,mul_one,zero_sub,id_eq] using c.div add (hne w hw y)
  have Res := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    ((show ∀ᶠ w in 𝓝 z,w∈s from hs).mono fun w hw=>(hAI w hw).aestronglyMeasurable)
    (signed_resolvent_integrable_nonreal μ q hq z hz) hDm bound (hq.norm.div_const (R^2)) der
  exact Res.2.differentiableAt.differentiableWithinAt

theorem signed_resolvent_decay_with_positive_real_part (μ : Measure ℝ) (q : ℝ→ℝ)
    (hq : Integrable q μ) (hpos : ∀ᵐ y ∂μ,0≤y) :
    Tendsto (fun x : ℝ=>signedComplexResolvent μ q ((x:ℂ)-I)) atTop (𝓝 0) := by
  have hb : ∀ᶠ x : ℝ in atTop, ‖signedComplexResolvent μ q ((x:ℂ)-I)‖≤
      (∫ y : ℝ,‖q y‖ ∂μ)/x := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    unfold signedComplexResolvent
    rw [←integral_div]
    apply norm_integral_le_of_norm_le (hq.norm.div_const x)
    filter_upwards [hpos] with y hy
    have D : x≤‖(y:ℂ)+((x:ℂ)-I)‖ := by
      have H := Complex.abs_re_le_norm ((y:ℂ)+((x:ℂ)-I))
      simp only [Complex.add_re,Complex.ofReal_re,Complex.sub_re,Complex.I_re,sub_zero] at H
      exact (show x≤|y+x| by rw [abs_of_pos (by linarith)]; linarith).trans H
    rw [norm_div,Complex.norm_real]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hx D
  apply squeeze_zero_norm' hb
  have T := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ=>x⁻¹) atTop (𝓝 0)).const_mul (∫ y : ℝ,‖q y‖ ∂μ)
  simp only [mul_zero] at T
  exact T.congr (fun x=>by simp [div_eq_mul_inv])

theorem lower_analytic_equality_from_imaginary_trace (F G : ℂ→ℂ) (B : ℝ)
    (hF : DifferentiableOn ℂ F Lower) (hG : DifferentiableOn ℂ G Lower)
    (hB : ∀ z∈Lower, |(F z-G z).im|≤B)
    (hTr : ∀ x : ℝ, Tendsto (fun z=>(F z-G z).im) (𝓝[Lower] (x:ℂ)) (𝓝 0))
    (decF : Tendsto (fun x : ℝ=>F ((x:ℂ)-I)) atTop (𝓝 0))
    (decG : Tendsto (fun x : ℝ=>G ((x:ℂ)-I)) atTop (𝓝 0)) :
    EqOn F G Lower := by
  let H := fun z=>F z-G z
  have hHd : DifferentiableOn ℂ H Lower := hF.sub hG
  have im0 (z : ℂ) (hz : z∈Lower) : (H z).im=0 :=
    imaginary_lower_unique_boundary_only H B hHd hB hTr z hz
  have hO : IsOpen Lower := isOpen_lt Complex.continuous_im continuous_const
  have hHp : AnalyticOnNhd ℂ H Lower := hHd.analyticOnNhd hO
  have hL : IsPreconnected Lower := (convex_halfSpace_im_lt (0:ℝ)).isPreconnected
  have hp (x : ℝ) : (x:ℂ)-I∈Lower := by change (((x:ℂ)-I).im)<0; simp
  have C : ∃ c, ∀ z∈Lower, H z=c := by
    rcases hHp.is_constant_or_isOpen hL with C|O
    · exact C
    · exfalso
      have hImg := O Lower subset_rfl hO
      have mem : H (-I)∈H '' Lower := ⟨-I,by change (-I).im<0; simp,rfl⟩
      have nh : H '' Lower∈𝓝 (H (-I)) := hImg.mem_nhds mem
      have imH : (H (-I)).im=0 := im0 _ (by change (-I).im<0; simp)
      obtain ⟨r,hr,br⟩ := Metric.mem_nhds_iff.mp nh
      have v : H (-I)+(r/2:ℝ)*I∈ball (H (-I)) r := by
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,norm_I,mul_one]
        rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0<r/2)]
        linarith
      obtain ⟨w,hw,E⟩ := br v
      have X := congrArg Complex.im E
      simp [Complex.mul_im,imH,im0 w hw] at X
      linarith
  obtain ⟨c,hc⟩ := C
  have hDec : Tendsto (fun _ : ℝ=>c) atTop (𝓝 0) :=
    (by simpa only [sub_zero] using decF.sub decG : Tendsto (fun x : ℝ=>H ((x:ℂ)-I)) atTop (𝓝 0)).congr'
      (.of_forall fun x=>hc _ (hp x))
  have c0 : c=0 := tendsto_nhds_unique tendsto_const_nhds hDec
  intro z hz
  exact sub_eq_zero.mp ((hc z hz).trans c0)

#print axioms signed_resolvent_integrable_nonreal
#print axioms signed_resolvent_differentiable_lower
#print axioms signed_resolvent_decay_with_positive_real_part
#print axioms lower_analytic_equality_from_imaginary_trace
end SAQG.Release.Section33
