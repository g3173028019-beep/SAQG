import Release.Section33SignedAnalyticContour
import Release.Section33ActualClampedCubicContour
import Release.Section33SignedSpectralMoments

/-! The same normalized clamped measure and the same actual positive
released spectrum give the original **unsubtracted** signed cubic
representation. No analytic matching or integrability premise repeats
its conclusion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter MeasureTheory Complex
open scoped Topology ENNReal
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.LogDispersion SAQG.Release.RecordBandOptics SAQG.Release.HalfLineOptical
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredAllTimelike
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.ActualInverseMoments
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.FirstBandOpeningBound

private theorem positive_gap_vertical_tendsto (μ : Measure ℝ) (f : ℝ→ℝ)
    (hf : Integrable f μ) (b x : ℝ) (hb : 0<b) (hx : 0≤x)
    (hS : ∀ᵐ y ∂μ,b≤y) :
    Tendsto (fun e : ℝ=>signedComplexResolvent μ f ((x:ℂ)-(e:ℂ)*I))
      (𝓝[>] (0:ℝ)) (𝓝 (signedComplexResolvent μ f (x:ℂ))) := by
  unfold signedComplexResolvent
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun y : ℝ=>‖f y‖/(b+x))
    ?_ ?_ (hf.norm.div_const _) ?_
  · exact .of_forall fun e=> by
      simp only [div_eq_mul_inv]
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
        (((Complex.continuous_ofReal.measurable.add_const ((x:ℂ)-(e:ℂ)*I)).inv).aestronglyMeasurable)
  · exact .of_forall fun e=>hS.mono (fun y hy=>by
      have C := Complex.abs_re_le_norm ((y:ℂ)+((x:ℂ)-(e:ℂ)*I))
      simp only [Complex.add_re,Complex.ofReal_re,Complex.sub_re,Complex.mul_re,
        Complex.I_re,Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_zero] at C
      have D : b+x≤‖(y:ℂ)+((x:ℂ)-(e:ℂ)*I)‖ :=
        (show b+x≤|y+x| by rw [abs_of_pos (by linarith)]; linarith).trans C
      rw [norm_div,Complex.norm_real]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) D)
  · refine hS.mono fun y hy=>?_
    have E : (0:ℝ)<y+x := by linarith
    have E' : (y:ℂ)+(x:ℂ)≠0 := by rw [←Complex.ofReal_add]; exact_mod_cast E.ne'
    have E0 : (y:ℂ)+((x:ℂ)-((0:ℝ):ℂ)*I)≠0 := by simpa only [Complex.ofReal_zero,zero_mul,sub_zero] using E'
    have cD : Continuous (fun e : ℝ=>(y:ℂ)+((x:ℂ)-(e:ℂ)*I)) := by fun_prop
    have c : ContinuousAt (fun e : ℝ=>(f y:ℂ)/((y:ℂ)+((x:ℂ)-(e:ℂ)*I))) 0 :=
      continuousAt_const.div cD.continuousAt E0
    simpa only [Complex.ofReal_zero,zero_mul,sub_zero] using
      c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

private theorem integral_real_resolvent (μ : Measure ℝ) (f : ℝ→ℝ) (x : ℝ) :
    signedComplexResolvent μ f (x:ℂ) = ((signedResolvent μ f x:ℝ):ℂ) := by
  unfold signedComplexResolvent signedResolvent
  rw [←integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ (fun y=>by push_cast; rfl))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_actual_unsubtracted_signed_cubic
    (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S))
    (N : Measure ℝ)
    (hN : RetardedPresentation (mixedExposureShearMeasure S x a b δ hx hδ hg) M
      (MixedInverse.physicalInertia (mixedExposureShearMeasure S x a b δ hx hδ hg) M) N)
    (hSupp : N.restrict (Ioi (4*lowest S x))=N) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    let g := fun s=>tidalCoupling F s (fixedLip p M lo s)
    (∀ z : ℂ, z.im<0 → signedComplexResolvent N g z=normalizedCubicDrive P z) ∧
      (∀ z : ℝ, 0≤z → signedResolvent N g z= -3*(cubicEuclideanU P z)^3) ∧
      (∫ y,g y ∂N)=0 ∧ (∫ y,y*g y ∂N)=0 ∧ (∫ y,y^2*g y ∂N)= -3 := by
  intro Q F P p lo g
  let q := actualSignedCutWeight S F M x a b
  let n := halfDensity p M lo
  let μ := (volume : Measure ℝ).restrict (Ioi lo)
  have qM : Measurable q := actualSignedCutWeight_measurable S F M x a b
  have qI : Integrable q := by
    simpa only [pow_zero,one_mul] using
      (original_actual_cut_moments_absolute S M x a b δ hM hx ha hb hδ hg hv hd).1 0 (by decide)
  have qw : Integrable (fun y : ℝ=>q y/(1+|y|)) := qI.abs.mono'
    (qM.div (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y=>by
      simp only [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0≤1+|y|)]
      exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg y)))
  have nM : Measurable n := halfDensity_measurable p
    (actualClampedDensity_measurable S x a b).ennreal_toReal M lo
  have nn : ∀ᵐ s ∂μ, 0≤n s :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (fun s hs=>
      (actual_halfDensity_pos S M x a b δ s hM hx ha hb hδ hg hv hd hs).le)
  have D : N=μ.withDensity (fun s=>ENNReal.ofReal (n s)) := hSupp.symm.trans
    (actual_released_halfLine S M x a b δ hM hx ha hb hδ hg hv hd N hN)
  have Gdens (z : ℂ) : signedComplexResolvent N g z=signedComplexResolvent volume q z := by
    unfold signedComplexResolvent
    have nm : Measurable (fun s : ℝ=>ENNReal.ofReal (n s)) := ENNReal.measurable_ofReal.comp nM
    rw [D,integral_withDensity_eq_integral_toReal_smul (μ := μ)
      nm (ae_of_all _ fun _=>ENNReal.ofReal_lt_top) (fun y : ℝ=>(g y:ℂ)/((y:ℂ)+z))]
    have H : (∫ y, (ENNReal.ofReal (n y)).toReal • ((g y:ℂ)/((y:ℂ)+z)) ∂μ) =
        ∫ y, (q y:ℂ)/((y:ℂ)+z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [nn] with y h
      rw [ENNReal.toReal_ofReal h,Complex.real_smul]
      change ((n y:ℝ):ℂ)*((g y:ℂ)/((y:ℂ)+z)) = ((g y*n y:ℝ):ℂ)/((y:ℂ)+z)
      push_cast
      ring
    rw [H,←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      by_cases hy : y∈Ioi lo
      · exact indicator_of_mem hy _
      · rw [indicator_of_notMem hy]
        change (0:ℂ)=(q y:ℂ)/((y:ℂ)+z)
        have hzero : q y=0 := (actual_cut_combination_zero_below S F M x a b y (le_of_not_gt hy)).1
        rw [hzero,Complex.ofReal_zero,zero_div]
  have F0 : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hδ hg).1
  have hQ : Q.mu univ≠0 := by
    intro e
    unfold F MixedInverse.physicalInertia at F0
    simp [Measure.real_def,e] at F0
  have : IsProbabilityMeasure P := normalized_actual_clamped_probability Q hQ
  have pS : ∀ᵐ y ∂P, lo≤y :=
    Measure.ae_smul_measure ((actual_lowest_support S x a b δ hx hδ hg).mono fun _ h=>h.le) _
  have lo0 : 0<lo := by
    unfold lo; rw [lowest_eq S x hx]
    positivity [(loadedPort S x hx).positive (firstIndex S x hx)]
  have p0 : ∀ᵐ y ∂P,0≤y := pS.mono (fun _ hy=>lo0.le.trans hy)
  have nS : ∀ᵐ y ∂N, lo≤y := by
    have H := ae_restrict_mem (μ := N) (measurableSet_Ioi (a := lo))
    rw [hSupp] at H
    exact H.mono fun _ hy=>hy.le
  have GI := original_actual_released_cubic_moments_finite S M x a b δ hM hx ha hb hδ hg hv hd N hN hSupp
  have G0 : Integrable g N := by simpa using GI.1 0 (by decide)
  have G1 : Integrable (fun y=>y*g y) N := by simpa using GI.1 1 (by decide)
  have G2 : Integrable (fun y=>y^2*g y) N := GI.1 2 (by decide)
  have PI : Integrable (fun _ : ℝ=>(1:ℝ)) P := integrable_const 1
  obtain ⟨A,_,FA,FL,qC,qB⟩ := original_actual_clamped_cubic_joint_lower S M x a b δ hM hx ha hb hδ hg hv hd
  have lower : EqOn (signedComplexResolvent N g) (normalizedCubicDrive P) Lower := by
    refine lower_analytic_equality_from_imaginary_trace _ _ (Real.pi*(A/Real.pi)+A)
      (signed_resolvent_differentiable_lower N g G0)
      ((signed_resolvent_differentiable_lower P (fun _=>1) PI).pow 3 |>.const_mul (-3:ℂ)) ?_ ?_
      (signed_resolvent_decay_with_positive_real_part N g G0 hN.1) ?_
    · intro z hz
      rw [Complex.sub_im,Gdens]
      exact (abs_sub _ _).trans (add_le_add (signed_poisson_im_uniform_bound q (A/Real.pi) qM qB qw z hz) (FA z hz))
    · intro t
      have G := signed_poisson_joint_boundary q (A/Real.pi) (-t) qM qB qC.continuousAt qw
      have FJ : Tendsto (fun z=>(normalizedCubicDrive P z).im)
          (𝓝[Lower] (-((-t:ℝ):ℂ))) (𝓝 (Real.pi*q (-t))) := FL (-t)
      have W := (G.sub FJ)
      have W' : Tendsto (fun z=>(signedComplexResolvent volume q z).im-(normalizedCubicDrive P z).im)
          (𝓝[Lower] (t:ℂ)) (𝓝 0) := by simpa only [Complex.ofReal_neg,neg_neg,sub_self,Pi.sub_apply] using W
      exact W'.congr (fun z=>by rw [Complex.sub_im,Gdens])
    · have H := signed_resolvent_decay_with_positive_real_part P (fun _=>1) PI p0
      simpa only [normalizedCubicDrive,zero_pow (by decide : (3:ℕ)≠0),mul_zero] using (H.pow 3).const_mul (-3:ℂ)
  have R (z : ℝ) (hz : 0≤z) : signedResolvent N g z= -3*(cubicEuclideanU P z)^3 := by
    have Gn := positive_gap_vertical_tendsto N g G0 lo z lo0 hz nS
    have Pn := positive_gap_vertical_tendsto P (fun _=>1) PI lo z lo0 hz pS
    have Ln : Tendsto (fun e : ℝ=>normalizedCubicDrive P ((z:ℂ)-(e:ℂ)*I))
        (𝓝[>] (0:ℝ)) (𝓝 (normalizedCubicDrive P (z:ℂ))) := (Pn.pow 3).const_mul (-3:ℂ)
    have eq : signedComplexResolvent N g (z:ℂ)=normalizedCubicDrive P (z:ℂ) := by
      apply tendsto_nhds_unique Gn
      refine Ln.congr' ?_
      filter_upwards [show ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ),0<e from self_mem_nhdsWithin] with e he
      have h : (z:ℂ)-(e:ℂ)*I∈Lower := by
        change (((z:ℂ)-(e:ℂ)*I).im)<0
        simp [Complex.mul_im,he]
      exact (lower h).symm
    apply Complex.ofReal_injective
    rw [←integral_real_resolvent]
    rw [eq]
    unfold normalizedCubicDrive
    rw [integral_real_resolvent]
    push_cast
    rfl
  refine ⟨fun z hz=>lower hz,R,original_three_signed_spectral_moments N g hN.1 G0 G1 G2 ?_⟩
  have H := actual_cubic_drive_euclidean_leading P p0
  exact H.congr' ((eventually_ge_atTop (0:ℝ)).mono (fun z hz=>by
    change z^3*(-3*cubicEuclideanU P z^3)=z^3*signedResolvent N g z
    rw [R z hz]))

#print axioms original_actual_unsubtracted_signed_cubic
end SAQG.Release.Section33
