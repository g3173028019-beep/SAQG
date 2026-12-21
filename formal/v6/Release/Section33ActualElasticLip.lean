import Release.Section33ActualElasticGrowth
import Release.Section33PhysicalElasticVertical

/-! The actual lower lip of the same released continuum identifies the
spin-two PV coefficient itself, not just a formal asymptotic function. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Filter MeasureTheory Complex
open scoped Topology ENNReal
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.RecordBandOptics
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.MeasuredAllTimelike SAQG.Release.ReleasedMeasureUnique
open SAQG.Release.HighEnergyPV SAQG.Release.PrincipalValue

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem g_compact_extension_continuous (F lo : ℝ) (F₀ : F≠0) (lo₀ : 0<lo)
    (K : ℝ→ℂ) (HK : ContinuousOn K (Ici lo)) :
    ContinuousOn (fun s=>tidalCoupling F s (K s)) (Ici lo) := by
  have hS : Continuous (fun s : ℝ => -(s:ℂ)) := by fun_prop
  have hS₀ (s : ℝ) (hs : s∈Ici lo) : (-(s:ℂ))≠0 :=
    neg_ne_zero.mpr (by exact_mod_cast (lo₀.trans_le hs).ne')
  have hF₀ : (F:ℂ)≠0 := by exact_mod_cast F₀
  have hH : ContinuousOn (fun s=>hLip F s (K s)) (Ici lo) :=
    HK.div (hS.continuousOn.const_mul (F:ℂ)) (fun s hs=>mul_ne_zero hF₀ (hS₀ s hs))
  have hU : ContinuousOn (fun s=>uLip F s (K s)) (Ici lo) :=
    (continuousOn_const.sub hH).div hS.continuousOn hS₀
  have N := Complex.continuous_normSq.comp_continuousOn hH
  have R := Complex.continuous_re.comp_continuousOn hU
  have I' := Complex.continuous_im.comp_continuousOn hU
  exact (N.const_mul (-3*F)).mul (((R.pow 2).const_mul 3).sub (I'.pow 2))

theorem original_actual_elastic_cut_globally_bounded (S : SpectralPort ι)
    (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    ∃ B : ℝ,∀ s, |squareCutWeight S F M x a b s|≤B := by
  intro Q F
  let lo := 4*lowest S x
  let p := clampedRepresentative S x a b
  let g := fun s=>tidalCoupling F s (fixedLip p M lo s)
  let W := fun s=>tidalCoupling F s (pairLipValue p M s (lo/8))
  have F0 : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hδ hg).1
  have lo0 : 0<lo := by
    unfold lo; rw [lowest_eq S x hx]
    positivity [(loadedPort S x hx).positive (firstIndex S x hx)]
  have C := original_actual_clamped_compact_cut_continuous S M x a b δ hM hx ha hb hδ hg hv hd
  have WC : ContinuousOn W (Ici lo) := g_compact_extension_continuous F lo F0.ne' lo0 _ C.1
  have G0 : Tendsto g atTop (𝓝 0) := actual_cut_coupling_tendsTo_zero S M x a b δ hM hx ha hb hδ hg hv hd
  obtain ⟨T,H⟩ := eventually_atTop.mp (G0.abs.eventually_le_const (by norm_num : |(0:ℝ)|<1))
  obtain ⟨A,HA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (WC.mono (fun _ h=>h.1) : ContinuousOn W (Icc lo T))
  obtain ⟨B,B0,_,_,_,Q⟩ := original_actual_clamped_cubic_joint_lower S M x a b δ hM hx ha hb hδ hg hv hd
  refine ⟨max A 1*(B/Real.pi),?_⟩
  intro s
  rcases le_or_gt s lo with h|h
  · rw [(actual_cut_combination_zero_below S F M x a b s h).2,abs_zero]
    exact mul_nonneg ((by norm_num : (0:ℝ)≤1).trans (le_max_right _ _)) (div_nonneg B0 Real.pi_pos.le)
  · have H1 : |g s|≤max A 1 := by
      rcases le_or_gt T s with Hs|Hs
      · exact (H s Hs).trans (le_max_right _ _)
      · have E : g s=W s := congrArg (tidalCoupling F s) (C.2 s h).symm
        rw [E]
        exact (show |W s|≤A by simpa only [Real.norm_eq_abs] using HA s ⟨h.le,Hs.le⟩).trans (le_max_left _ _)
    change |g s*actualSignedCutWeight S F M x a b s|≤_
    rw [abs_mul]
    exact mul_le_mul H1 (Q s) (abs_nonneg _) ((by norm_num : (0:ℝ)≤1).trans (le_max_right _ _))

theorem original_actual_elastic_lower_lip_readback (S : SpectralPort ι)
    (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S))
    (N : Measure ℝ)
    (hN : RetardedPresentation (mixedExposureShearMeasure S x a b δ hx hδ hg) M
      (MixedInverse.physicalInertia (mixedExposureShearMeasure S x a b δ hx hδ hg) M) N)
    (hSupp : N.restrict (Ioi (4*lowest S x))=N) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    let g := fun s=>tidalCoupling F s (fixedLip p M lo s)
    let w := squareCutWeight S F M x a b
    ∀ᶠ s : ℝ in atTop, Tendsto (fun ε : ℝ=>
      ((s^6/(1920*Real.pi*F^2):ℝ):ℂ)*
        signedComplexResolvent N (fun y=>g y^2) (Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ)) (𝓝 (spinTwo w F s)) := by
  intro Q F p lo g w
  let n := halfDensity p M lo
  let μ := (volume : Measure ℝ).restrict (Ioi lo)
  have nM : Measurable (fun s : ℝ=>ENNReal.ofReal (n s)) := ENNReal.measurable_ofReal.comp
    (halfDensity_measurable p (actualClampedDensity_measurable S x a b).ennreal_toReal M lo)
  have nn : ∀ᵐ y ∂μ,0≤n y :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (fun s hs=>
      (actual_halfDensity_pos S M x a b δ s hM hx ha hb hδ hg hv hd hs).le)
  have Nd : N=μ.withDensity (fun s=>ENNReal.ofReal (n s)) := hSupp.symm.trans
    (actual_released_halfLine S M x a b δ hM hx ha hb hδ hg hv hd N hN)
  have E (z : ℂ) : signedComplexResolvent N (fun y=>g y^2) z=signedComplexResolvent volume w z := by
    unfold signedComplexResolvent
    rw [Nd,integral_withDensity_eq_integral_toReal_smul (μ := μ) nM
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top) (fun y : ℝ=>((g y^2:ℝ):ℂ)/((y:ℂ)+z))]
    have H : (∫ y, (ENNReal.ofReal (n y)).toReal • (((g y^2:ℝ):ℂ)/((y:ℂ)+z)) ∂μ) =
        ∫ y, (w y:ℂ)/((y:ℂ)+z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [nn] with y h
      rw [ENNReal.toReal_ofReal h,Complex.real_smul]
      change ((n y:ℝ):ℂ)*(((g y^2:ℝ):ℂ)/((y:ℂ)+z))=((g y*(g y*n y):ℝ):ℂ)/((y:ℂ)+z)
      push_cast
      ring
    rw [H,←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      by_cases hy : y∈Ioi lo
      · exact indicator_of_mem hy _
      · rw [indicator_of_notMem hy]
        change (0:ℂ)=(w y:ℂ)/((y:ℂ)+z)
        have Z : w y=0 := (actual_cut_combination_zero_below S F M x a b y (le_of_not_gt hy)).2
        rw [Z,Complex.ofReal_zero,zero_div]
  have hm : Measurable w := actual_squareCutWeight_measurable S F M x a b
  have hw : Integrable w := (original_actual_cut_moments_absolute S M x a b δ hM hx ha hb hδ hg hv hd).2
  obtain ⟨B,hB⟩ := original_actual_elastic_cut_globally_bounded S M x a b δ hM hx ha hb hδ hg hv hd
  obtain ⟨D,D0,H⟩ := original_actual_elastic_density_short_holder S M x a b δ hM hx ha hb hδ hg hv hd
  have g0 : Tendsto g atTop (𝓝 0) := actual_cut_coupling_tendsTo_zero S M x a b δ hM hx ha hb hδ hg hv hd
  have q4 := original_actual_signed_cut_high_coefficient S M x a b δ 1 hM hx ha hb hδ hg hv hd (by norm_num)
  have w4 : Tendsto (fun s=>s^4*w s) atTop (𝓝 0) := by
    have V := g0.mul q4
    rw [zero_mul] at V
    exact V.congr (fun s=>by
      change g s*(s^4*actualSignedCutWeight S F M x a b s)=
        s^4*(g s*actualSignedCutWeight S F M x a b s)
      ring)
  have hT : ∀ᶠ s : ℝ in atTop, |w s|≤1/s^4 := by
    filter_upwards [w4.abs.eventually_le_const (by norm_num : |(0:ℝ)|<1),
      eventually_gt_atTop (0:ℝ)] with s h s0
    rw [abs_mul,abs_of_pos (pow_pos s0 4)] at h
    exact (le_div_iff₀ (pow_pos s0 4)).2 (by simpa only [mul_comm] using h)
  have near : ∀ᶠ s : ℝ in atTop, 0≤D/s^4 ∧ ∀ y, |y-s|<1 → |w y-w s|≤(D/s^4)*Real.sqrt |y-s| :=
    H.mono (fun s h=>⟨by positivity,h⟩)
  have I := eventually_integrable_pv_of_quartic_half_holder w (fun s=>D/s^4) 1 (by norm_num) hw hm hT near
  filter_upwards [near,I] with s hs hI
  have hC : ContinuousAt w s := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have E : ∀ᶠ t in 𝓝 s, ‖w t-w s‖≤(D/s^4)*Real.sqrt |t-s| := by
      have b : ∀ᶠ t : ℝ in 𝓝 s, |t-s|<1 := by
        change {t : ℝ | |t-s|<1}∈𝓝 s
        exact Metric.ball_mem_nhds _ (by norm_num)
      exact b.mono fun t h=>by simpa only [Real.norm_eq_abs] using hs.2 t h
    refine squeeze_zero' (.of_forall fun _=>norm_nonneg _) E ?_
    have T : Continuous (fun t : ℝ=>(D/s^4)*Real.sqrt |t-s|) := by fun_prop
    simpa using T.tendsto s
  have U := signed_vertical_from_integrable_pv_remainder w s (s/2) B hm hw hB hC hI
  refine (U.const_mul ((s^6/(1920*Real.pi*F^2):ℝ):ℂ)).congr (fun ε=>?_ )
  rw [E]

#print axioms original_actual_elastic_cut_globally_bounded
#print axioms original_actual_elastic_lower_lip_readback
end SAQG.Release.Section33
