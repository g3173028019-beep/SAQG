import Release.ReleasedDensityTail
import Release.RecordBandOptics

/-! The factor entering optical production is the same literal cubic
record coupling on the true clamped lower lip, not an independently
chosen tail. The optical decay does not establish principal-value
derivative controls, which are a separate requirement. -/
namespace SAQG.Release.Section33
open Filter Complex SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open SAQG.Release.RecordBandOptics SAQG.Release.ReleasedDensityTail
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

private theorem hLip_exact_re_im (F s : ℝ) (K : ℂ) :
    (hLip F s K).re= -K.re/(F*s) ∧ (hLip F s K).im= -K.im/(F*s) := by
  have D : (F:ℂ)*(-(s:ℂ))=((-(F*s):ℝ):ℂ) := by push_cast; ring
  rw [hLip,D]
  simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,div_neg]
  constructor <;> ring

private theorem uLip_exact_scaled (F s : ℝ) (K : ℂ) (s0 : s≠0) :
    s*(uLip F s K).re=(hLip F s K).re-1 ∧
      s*(uLip F s K).im=(hLip F s K).im := by
  unfold uLip
  rw [←Complex.ofReal_neg]
  simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,div_neg,zero_sub]
  constructor
  · field_simp [s0]
    ring
  · field_simp [s0]

private theorem log_ratio_at_top (m : ℝ) (hm : 0<m) :
    Tendsto (fun s=>Real.log (s/m)/s) atTop (𝓝 0) := by
  have base := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp (tendsto_id.atTop_div_const hm)
  have scaled := base.div_const m
  norm_num at scaled ⊢
  refine scaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  change Real.log (s/m)/(s/m)/m=Real.log (s/m)/s
  field_simp [hm.ne',hs.ne']

theorem actual_cubic_tidal_boundary_decay
    (K : ℝ→ℂ) (F m C zI : ℝ) (hF : 0<F) (hm : 0<m)
    (reLo : Tendsto (fun s=>(K s).re/Real.log (s/m)) atTop (𝓝 C))
    (imLo : Tendsto (fun s=>(K s).im) atTop (𝓝 zI)) :
    Tendsto (fun s=>s^4*tidalCoupling F s (K s)/(Real.log (s/m))^2)
      atTop (𝓝 (-9*C^2/F)) := by
  let L := fun s=>Real.log (s/m)
  let H := fun s=>hLip F s (K s)
  let U := fun s=>uLip F s (K s)
  have Lt : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hm)
  have imLg := imLo.div_atTop Lt
  have N : Tendsto (fun s=>Complex.normSq (K s)/(L s)^2) atTop (𝓝 (C^2)) := by
    have T := (reLo.pow 2).add (imLg.pow 2)
    simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero] at T
    apply T.congr
    intro s
    change ((K s).re/L s)^2+((K s).im/L s)^2=_
    rw [div_pow,div_pow,←add_div,Complex.normSq_apply,pow_two,pow_two]
  have HR : Tendsto (fun s=>(H s).re) atTop (𝓝 0) := by
    have A := ((reLo.mul (log_ratio_at_top m hm)).neg.div_const F)
    simp only [mul_zero,neg_zero,zero_div] at A
    refine A.congr' ?_
    filter_upwards [eventually_gt_atTop (max m 0)] with s hs
    have h : 0<s := (le_max_right m 0).trans_lt hs
    have l : 0<L s := Real.log_pos ((lt_div_iff₀ hm).2 (by simpa using (le_max_left m 0).trans_lt hs))
    rw [(hLip_exact_re_im F s (K s)).1]
    change -((K s).re/L s*(L s/s))/F=_
    field_simp [hF.ne',h.ne',l.ne']
  have HI : Tendsto (fun s=>(H s).im) atTop (𝓝 0) := by
    have A := imLo.neg.div_atTop (tendsto_id.const_mul_atTop hF)
    exact A.congr (fun s=>(hLip_exact_re_im F s (K s)).2.symm)
  have UR : Tendsto (fun s=>s*(U s).re) atTop (𝓝 (-1)) := by
    have HH : Tendsto (fun s=>(H s).re-1) atTop (𝓝 (-1)) := by simpa only [zero_sub] using HR.sub_const 1
    apply HH.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact (uLip_exact_scaled F s (K s) hs.ne').1.symm
  have UI : Tendsto (fun s=>s*(U s).im) atTop (𝓝 0) := by
    apply HI.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact (uLip_exact_scaled F s (K s) hs.ne').2.symm
  have T := (N.div_const (F^2)).mul (((UR.pow 2).const_mul 3).sub (UI.pow 2)) |>.const_mul (-3*F)
  have Cn : -3*F*(C^2/F^2*(3*(-(1:ℝ))^2-0^2))= -9*C^2/F := by
    field_simp [hF.ne']; ring
  rw [Cn] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (max m 0)] with s hs
  have hs0 : 0<s := (le_max_right m 0).trans_lt hs
  have hL : 0<L s := Real.log_pos ((lt_div_iff₀ hm).2 (by simpa using (le_max_left m 0).trans_lt hs))
  have Hn : Complex.normSq (H s)=Complex.normSq (K s)/(F^2*s^2) := by
    unfold H hLip
    simp only [Complex.normSq_div,Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_ofReal,pow_two]
  unfold tidalCoupling
  change -3*F*(Complex.normSq (K s)/(L s)^2/F^2*
      (3*(s*(U s).re)^2-(s*(U s).im)^2))=
    s^4*(-3*F*Complex.normSq (H s)*(3*(U s).re^2-(U s).im^2))/(L s)^2
  rw [Hn]
  field_simp [hF.ne',hs0.ne',hL.ne']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_actual_measured_cubic_tidal_tail
    (S : SpectralPort ι) (M x a b δ m : ℝ) (hM : 0<M)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hm : 0<m) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia Q M
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    let K := fullLip Q (actualSamples S x a b) U M
    let C := M*a*b/(16*Real.pi^2)
    let g := fun s=>tidalCoupling F s (K s)
    let n := fun s=>highClampedAbsorption S M x a b s/(2*Real.pi*Complex.normSq (K s))
    Tendsto (fun s=>s^4*g s/(Real.log (s/m))^2) atTop (𝓝 (-9*C^2/F)) ∧
      Tendsto (fun s=>Real.pi*s^6/(12*F^2)*(g s)^2*n s) atTop (𝓝 0) := by
  intro Q F U K C g n
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg).1
  have hRe : Tendsto (fun s=>(K s).re/Real.log (s/m)) atTop (𝓝 C) :=
    physical_real_lip_log_coefficient S M x a b δ m hM.le hx ha.le hb.le hd hg hm
  have hAbs := actual_weighted_clamped_absorption_limit S M x a b hx ha.le hb.le
  have hU : 0<U := by
    have hs : 0≤∑ i,S.mass i^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
    unfold U MixedKernelLog.ceilingMass
    linarith
  have hIm : Tendsto (fun s=>(K s).im) atTop (𝓝 (-(M*a*b/(8*Real.pi))/2)) := by
    apply (hAbs.neg.div_const 2).congr'
    filter_upwards [eventually_gt_atTop (16*U)] with s hs
    have hs' : 0<s := by linarith
    unfold K
    rw [fullLip_imaginary_exact Q (actualSamples S x a b) U M s hs'.ne']
    unfold highClampedAbsorption
    change _ = -(Real.pi*(M/(32*Real.pi^2))*highWeight U (actualSamples S x a b) s)
    ring
  have G := actual_cubic_tidal_boundary_decay K F m C _ hF hm hRe hIm
  refine ⟨G,?_⟩
  have N := physical_released_density_tail S M x a b δ m hM hx ha hb hd hg hm
  have log := (log_ratio_at_top m hm).pow 2
  have T := (((G.pow 2).mul N).mul log).const_mul (Real.pi/(12*F^2))
  simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (max m 0)] with s hs
  have h : 0<s := (le_max_right m 0).trans_lt hs
  have L : 0<Real.log (s/m) := Real.log_pos ((lt_div_iff₀ hm).2 (by simpa using (le_max_left m 0).trans_lt hs))
  change (Real.pi/(12*F^2))*(((s^4*g s/(Real.log (s/m))^2)^2*
      ((Real.log (s/m))^2*n s))*(Real.log (s/m)/s)^2)=
    Real.pi*s^6/(12*F^2)*(g s)^2*n s
  field_simp [h.ne',L.ne',hF.ne']

#print axioms actual_cubic_tidal_boundary_decay
#print axioms original_actual_measured_cubic_tidal_tail
end
end SAQG.Release.Section33
