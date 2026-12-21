import Release.Section32ActualOpeningAbelC1
import Release.Section32FirstPhaseDerivative

/-! Exact remaining one-sided bottleneck in the original measured
first opening: the true smooth imaginary Abel factor is already known.
A C¹ extension of the real principal value is the only analytic
regularity premise in the resulting phase-sign certificate. -/
namespace SAQG.Release.Section32
open Set Filter MeasureTheory Complex SAQG.Release.MetricContinuum
open scoped Topology ContDiff
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredFirstBranch
open SAQG.Release.MeasuredFirstOpening SAQG.Release.PrincipalValue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

theorem original_first_phase_from_real_and_abel_C1
    (H : ℝ→ℂ) (a : ℝ) (P C : ℝ→ℝ)
    (PC : ContDiffAt ℝ 1 P 0) (CC : ContDiffAt ℝ 1 C 0)
    (PP : 0<P 0) (CP : 0<C 0)
    (A : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),(H (a+h)).re=P h ∧
      (H (a+h)).im=h*Real.sqrt h*C h) :
    ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),0<deriv (polePhase H) (a+h) := by
  let D : ℝ→ℝ := fun h=>P h^2+h^3*C h^2
  let B : ℝ→ℝ := fun h=>C h/Real.sqrt (D h)
  have DD : ContDiffAt ℝ 1 D 0 :=
    (PC.pow 2).add ((contDiffAt_id.pow 3).mul (CC.pow 2))
  have DP : 0<D 0 := by dsimp [D]; positivity
  have BP : 0<B 0 := div_pos CP (Real.sqrt_pos.2 DP)
  have BC : ContDiffAt ℝ 1 B 0 :=
    CC.div (DD.sqrt DP.ne') (Real.sqrt_pos.2 DP).ne'
  apply original_first_window_phase_derivative_positive H a B BC BP
  have POS : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),0<P h := mem_nhdsWithin_of_mem_nhds
    (PC.continuousAt.preimage_mem_nhds (t:=Ioi (0:ℝ)) (isOpen_Ioi.mem_nhds PP))
  filter_upwards [A,POS,self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with h R HP E
  have R₂ : ‖H (a+h)‖=Real.sqrt (D h) := by
    rw [Complex.norm_def,Complex.normSq_apply,R.1,R.2]
    congr 1
    unfold D
    rw [show (h*Real.sqrt h*C h)*(h*Real.sqrt h*C h)=
        h^2*(Real.sqrt h)^2*C h^2 by ring,Real.sq_sqrt E.le]
    ring
  refine ⟨by rw [R.1]; exact HP.le,?_⟩
  rw [R.2,R₂]
  unfold B
  ring

private theorem extract_pairLip (p : ℝ→ℝ) (M F s r : ℝ) (MF : 0<F) (S : 0<s) :
    Threshold.normalizedLip (fun x=>pairLipValue p M x r) F s=
      ((M/(32*Real.pi^2*F):ℝ):ℂ)*
      (((principalValue (weightedSpectralDensity p) s r : ℝ):ℂ)+
        ((Real.pi*weightedSpectralDensity p s:ℝ):ℂ)*I) := by
  unfold Threshold.normalizedLip pairLipValue
  push_cast
  have N : (F:ℂ)≠0 := by exact_mod_cast MF.ne'
  have Z : (s:ℂ)≠0 := by exact_mod_cast S.ne'
  have PN : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [N,Z,PN]

theorem original_measured_first_phase_if_real_pv_C1
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia P M
    let lo := 4*lowest S x
    let hi := min (4*lowest S (x+min a b))
      ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2)
    let R := fun h=>regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (FirstBandProfile.density R lo) (spectralDensity P)
    let p₀ := (Iic lo).piecewise (fun _ => (0:ℝ)) p
    let r := (hi-lo)/4
    let K := fun s=>pairLipValue p₀ M s r
    ContDiffAt ℝ 1 (fun h=>principalValue (weightedSpectralDensity p₀) (lo+h) r) 0 →
      ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),0<deriv (polePhase (Threshold.normalizedLip K F)) (lo+h) := by
  intro P F lo hi R p p₀ r K PV
  obtain ⟨BAND,_,_,_⟩ := actual_first_edge_observables S B M x a b δ hM hx ha hb hd hg hv hDist
  change lo<hi at BAND
  obtain ⟨Ks,KS,_,KL,_⟩ :=
    MeasuredFirstPhase.actual_first_opening_phase S B M x a b δ hM hx ha hb hd hg hv hDist
  change Tendsto (fun h : ℝ=>K (lo+h)) (𝓝[>] (0:ℝ)) (𝓝 ((Ks:ℝ):ℂ)) at KL
  have F₀ : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg).1
  have lo₀ : 0<lo := by
    have h : 0<lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
    unfold lo
    positivity
  let w := M/(32*Real.pi^2)
  let c := w/F
  have W : 0<w := by dsimp [w]; positivity
  have C : 0<c := div_pos W F₀
  let L : ℝ→ℝ := fun h=>principalValue (weightedSpectralDensity p₀) (lo+h) r
  let D : ℝ→ℝ := fun h=>c*Real.pi*(Real.sqrt (lo+h)/(8*(lo+h)))*FirstBandProfile.average R h
  have LC : ContDiffAt ℝ 1 L 0 := PV
  have readK (h : ℝ) : (K (lo+h)).re=(-(lo+h))*w*L h := by
    change ((-(↑(lo+h):ℂ))*((w:ℝ):ℂ)*
      (((L h:ℝ):ℂ)+((Real.pi*weightedSpectralDensity p₀ (lo+h):ℝ):ℂ)*I)).re=_
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re]
  have T₁ : Tendsto (fun h : ℝ=>(K (lo+h)).re) (𝓝[>] (0:ℝ)) (𝓝 Ks) :=
    continuous_re.continuousAt.tendsto.comp KL
  have TC : ContinuousAt (fun h : ℝ=>(-(lo+h))*w*L h) 0 :=
    (((continuousAt_const.add continuousAt_id).neg).mul continuousAt_const).mul LC.continuousAt
  have hk : (-lo)*w*L 0=Ks := by
    have T : Tendsto (fun h : ℝ=>(K (lo+h)).re) (𝓝[>] (0:ℝ)) (𝓝 ((-lo)*w*L 0)) := by
      simp_rw [readK]
      simpa only [add_zero] using TC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    exact tendsto_nhds_unique T T₁
  have LP : 0<L 0 := by
    by_contra! Bad
    have A : (-lo)*w≤0 := (mul_neg_of_neg_of_pos (neg_neg_of_pos lo₀) W).le
    linarith [mul_nonneg_of_nonpos_of_nonpos A Bad]
  have J : ContDiffAt ℝ 1 (fun h : ℝ=>lo+h) 0 := contDiffAt_const.add contDiffAt_id
  have denC : ContDiffAt ℝ 1 (fun h : ℝ=>8*(lo+h)) 0 := contDiffAt_const.mul J
  have denZ : 8*(lo+(0:ℝ))≠0 := by rw [add_zero]; positivity
  have JZ : lo+(0:ℝ)≠0 := by simpa using lo₀.ne'
  have Cd : ContDiffAt ℝ 1 D 0 :=
    ((contDiffAt_const.mul ((J.sqrt JZ).div denC denZ))).mul
      (original_measured_opening_abel_factor_C1 S B x hx hv hDist)
  have R0 : R 0=1 := (lowest_ratio_regular S B x (min a b) hx (lt_min ha hb) hv hDist).2.1
  have beta : FirstBandProfile.average R 0=4/3 := by
    unfold FirstBandProfile.average
    simp only [zero_mul,zero_div,R0,mul_one,Threshold.beta_weight_mass]
  have D0 : 0<D 0 := by
    unfold D
    rw [beta,add_zero]
    positivity
  have E : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),0<h ∧ lo+h<hi := by
    have N : Iio (hi-lo)∈𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (sub_pos.mpr BAND) : Iio (hi-lo)∈𝓝 (0:ℝ))
    filter_upwards [N,self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with h hn hs
    exact ⟨hs,by linarith [show h<hi-lo from hn]⟩
  apply original_first_phase_from_real_and_abel_C1 (Threshold.normalizedLip K F) lo
    (fun h=>c*L h) D (contDiffAt_const.mul LC) Cd (mul_pos C LP) D0
  filter_upwards [E] with h H
  have A : lo<lo+h := by linarith [H.1]
  have B' : 0<lo+h := lo₀.trans A
  have rwP : p₀ (lo+h)=FirstBandProfile.density R lo (lo+h) := by
    unfold p₀ p
    rw [piecewise_eq_of_notMem _ _ _ (show lo+h∉Iic lo from not_le_of_gt A),
      piecewise_eq_of_mem _ _ _ (show lo+h∈Ioo lo hi from ⟨A,H.2⟩)]
  have ww : weightedSpectralDensity p₀ (lo+h)=FirstBandProfile.weight R lo (lo+h) := by
    unfold weightedSpectralDensity
    rw [rwP]
    unfold FirstBandProfile.density
    field_simp [B'.ne']
  rw [extract_pairLip _ _ _ _ _ F₀ B']
  change _=c*L h ∧ _=_
  constructor
  · unfold c w L
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.add_re,Complex.I_re,mul_zero,mul_one,add_zero,Complex.I_im]
    ring
  · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.add_im,Complex.I_re,mul_zero,mul_one,Complex.I_im]
    rw [ww]
    unfold FirstBandProfile.weight D c w
    rw [show lo+h-lo=h by ring]
    ring

#print axioms original_first_phase_from_real_and_abel_C1
#print axioms original_measured_first_phase_if_real_pv_C1
end
end SAQG.Release.Section32
