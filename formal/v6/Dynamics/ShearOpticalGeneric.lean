import Dynamics.MixedPairBoundary
import Release.ReleasedMeasureUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Generic version of the positive open-band optical inversion
proved for the source's matched spectrum in Release.ReleasedOpenBand.
The same proof is abstracted over a positive clamped measure and its
already-proved retarded presentation, so the mathematically distinct
commuting diagonal law can use it without any matched-port surrogate. -/
namespace SAQG.Full.Dynamics.ShearOpticalGeneric
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics SAQG.Release
open SAQG.Release.MeasuredTimelike SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.ReleasedIntervalInversion
open SAQG.Release.ReleasedMeasureUnique
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

/-- Requirements on the clamped representative, not on the released law.
They can be verified separately for the true isolated first (11) cut. -/
structure OpenBand (p : ℝ → ℝ) (a b : ℝ) : Prop where
  edge_pos : 0 < a
  ordered : a < b
  positive : ∀ s ∈ Ioo a b, 0 < p s
  lipschitz : ∀ l r : ℝ, a < l → l < r → r < b →
    ∃ C : ℝ≥0, LipschitzOnWith C (weightedSpectralDensity p) (Icc l r)

def bandRadius (a b s : ℝ) : ℝ := min (s-a) (b-s)/2

def bandLip (p : ℝ → ℝ) (M a b s : ℝ) : ℂ := pairLipValue p M s (bandRadius a b s)

def bandDensity (p : ℝ → ℝ) (M a b s : ℝ) : ℝ :=
  clampedPairAbsorption p M s/(2*Real.pi*Complex.normSq (bandLip p M a b s))

private theorem poisson_nonneg (s ε y : ℝ) (he : 0 < ε) :
    0≤Boundary.poisson s ε y := by unfold Boundary.poisson; positivity

private theorem squaredPoisson_integrable (N : Measure ℝ) [IsFiniteMeasure N]
    (s ε : ℝ) (he : 0 < ε) :
    Integrable (fun y : ℝ => y^2*Boundary.poisson s ε y) N := by
  refine Integrable.of_bound
    ((show Measurable (fun y : ℝ => y^2*Boundary.poisson s ε y) by
      unfold Boundary.poisson; fun_prop).aestronglyMeasurable) (2*ε+2*s^2/ε) ?_
  · apply ae_of_all
    intro y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg y) (poisson_nonneg s ε y he))]
    have hD : 0 < (y-s)^2+ε^2 := by positivity
    unfold Boundary.poisson
    rw [← mul_div_assoc,div_le_iff₀ hD]
    have h := sq_nonneg (y-2*s)
    have h₁ : y^2 ≤ 2*(y-s)^2+2*s^2 := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_right h₁ he.le
    have hp : 0 ≤ 2*s^2/ε*(y-s)^2 := by positivity
    have h₃ : 2*s^2/ε * ε^2 = 2*s^2*ε := by field_simp [he.ne']
    nlinarith [mul_nonneg (show 0 ≤ 2*ε by positivity) (sq_nonneg ε)]

private theorem lip_slice (p : ℝ → ℝ) (a b : ℝ) (H : OpenBand p a b)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    0 < bandRadius a b s ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ y, |y-s| < bandRadius a b s →
       |weightedSpectralDensity p y-weightedSpectralDensity p s| ≤ L*|y-s| := by
  let r := bandRadius a b s
  have hr : 0 < r := by
    unfold r bandRadius
    exact half_pos (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
  have h₁ : a < s-r := by
    have h := min_le_left (s-a) (b-s)
    unfold r bandRadius
    linarith [hs.1]
  have h₂ : s+r < b := by
    have h := min_le_right (s-a) (b-s)
    unfold r bandRadius
    linarith [hs.2]
  obtain ⟨L,hL⟩ := H.lipschitz _ _ h₁ (by linarith : s-r < s+r) h₂
  refine ⟨hr,L,L.2,?_⟩
  intro y hy
  have hy' := abs_lt.mp hy
  have hyI : y ∈ Icc (s-r) (s+r) := ⟨by linarith [hy'.1],by linarith [hy'.2]⟩
  have hsI : s ∈ Icc (s-r) (s+r) := ⟨by linarith,by linarith⟩
  simpa only [Real.dist_eq] using hL.dist_le_mul y hyI s hsI

private theorem band_state_compact_lower (p : ℝ → ℝ) (a b : ℝ) (H : OpenBand p a b)
    (l r : ℝ) (hl : a < l) (hlr : l < r) (hr : r < b) :
    ∃ c > 0, ∀ y ∈ Icc l r, c ≤ y^2*p y := by
  obtain ⟨L,hL⟩ := H.lipschitz l r hl hlr hr
  have hE : ContinuousOn (fun y : ℝ => y^2*p y) (Icc l r) := by
    have h := continuousOn_id.mul hL.continuousOn
    change ContinuousOn (fun y : ℝ => y*weightedSpectralDensity p y) (Icc l r) at h
    simpa [weightedSpectralDensity,pow_two,mul_assoc] using h
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr.le) hE
  have hz' : z ∈ Ioo a b := ⟨hl.trans_le hz.1,hz.2.trans_lt hr⟩
  have hzp : 0 < z := H.edge_pos.trans hz'.1
  exact ⟨z^2*p z,by positivity [H.positive z hz'],fun y hy => hm hy⟩

private theorem same_response (Q : PositiveShearMeasure) (M : ℝ) (z : ℂ) :
    clampedComplex Q M z = pairResponseComplex Q M z := by
  unfold clampedComplex pairResponseComplex
  rw [integral_const_mul]
  ring

private theorem actual_im_lower_of_band (Q : PositiveShearMeasure) (M : ℝ)
    (p : ℝ → ℝ) (hp : p =ᵐ[volume] spectralDensity Q)
    (hAc : Q.mu ≪ (volume : Measure ℝ))
    (s ε c : ℝ) (he : 0 < ε) (hc : 0 < c) (hM : 0 < M)
    (hLower : ∀ y ∈ Ioc (s-ε) (s+ε), c ≤ y^2*p y) :
    c*(M/(32*Real.pi^2)) ≤ -(clampedComplex Q M (Boundary.denominator s ε 0)).im := by
  let f := fun y : ℝ => y^2*Boundary.poisson s ε y
  let g := fun y : ℝ => y^2*p y*Boundary.poisson s ε y
  let J := Ioc (s-ε) (s+ε)
  have hQ := Q.finite
  have hI : Integrable f Q.mu := squaredPoisson_integrable Q.mu s ε he
  have hg : Integrable g := by
    have h := (integrable_rnDeriv_smul_iff hAc).2 hI
    apply h.congr
    filter_upwards [hp] with y hy
    change (spectralDensity Q y) • f y = g y
    rw [← hy]
    unfold f g
    rw [smul_eq_mul]
    ring
  have hg_pos : ∀ᵐ y ∂volume, 0 ≤ g y := hp.mono fun y hy => by
    unfold g
    rw [hy]
    unfold spectralDensity Boundary.poisson
    positivity
  have hEq : (∫ y, f y ∂Q.mu) = ∫ y, g y := by
    rw [← integral_rnDeriv_smul hAc]
    apply integral_congr_ae
    filter_upwards [hp] with y hy
    change spectralDensity Q y • f y = g y
    rw [← hy]
    unfold f g
    rw [smul_eq_mul]
    ring
  have hP (y : ℝ) (hy : y ∈ J) : (2*ε)⁻¹ ≤ Boundary.poisson s ε y := by
    have hleft := hy.1
    have hright := hy.2
    have hq : (y-s)^2 ≤ ε^2 := by
      nlinarith [mul_nonneg (show 0 ≤ ε-(y-s) by linarith) (show 0 ≤ ε+(y-s) by linarith)]
    have hD : 0 < (y-s)^2+ε^2 := by positivity
    unfold Boundary.poisson
    rw [le_div_iff₀ hD,mul_comm,← div_eq_mul_inv,div_le_iff₀ (show 0 < 2*ε by positivity)]
    nlinarith
  have hG (y : ℝ) (hy : y ∈ J) : c/(2*ε) ≤ g y := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (hLower y hy) (hP y hy) (by positivity) (hc.le.trans (hLower y hy))
  have hm : (∫ y in J, c/(2*ε)) = c := by
    simp only [J,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ s+ε-(s-ε))]
    field_simp [he.ne']
    ring
  have hMass : c ≤ ∫ y, g y := by
    rw [← hm]
    exact (setIntegral_mono_on (integrableOn_const (by simp)) hg.integrableOn
      measurableSet_Ioc hG).trans (setIntegral_le_integral hg hg_pos)
  have hLip := clamped_lip_im_exact Q M s ε he
  change -2*(clampedComplex Q M (Boundary.denominator s ε 0)).im =
     2*(M/(32*Real.pi^2))*(∫ y, f y ∂Q.mu) at hLip
  rw [hEq] at hLip
  have hh := mul_le_mul_of_nonneg_right hMass (show 0 ≤ M/(32*Real.pi^2) by positivity)
  nlinarith

private theorem actual_inverse_im_le_of_band (Q : PositiveShearMeasure) (M : ℝ)
    (p : ℝ → ℝ) (hp : p =ᵐ[volume] spectralDensity Q) (hAc : Q.mu ≪ (volume : Measure ℝ))
    (s ε c : ℝ) (he : 0 < ε) (hc : 0 < c) (hM : 0 < M)
    (hLower : ∀ y ∈ Ioc (s-ε) (s+ε), c ≤ y^2*p y) :
    ((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im ≤
      (c*(M/(32*Real.pi^2)))⁻¹ := by
  let K := clampedComplex Q M (Boundary.denominator s ε 0)
  let C := c*(M/(32*Real.pi^2))
  have hC : 0 < C := by unfold C; positivity
  have hIm : C ≤ -K.im := actual_im_lower_of_band Q M p hp hAc s ε c he hc hM hLower
  have hp' : 0 < -K.im := hC.trans_le hIm
  have hz : 0 < Complex.normSq K := by
    rw [Complex.normSq_apply]
    nlinarith [sq_pos_of_ne_zero (show K.im ≠ 0 by linarith)]
  change K⁻¹.im ≤ _
  rw [Complex.inv_im]
  calc
    _ ≤ (-K.im)⁻¹ := by
      rw [div_le_iff₀ hz,mul_comm,← div_eq_mul_inv,le_div_iff₀ hp',Complex.normSq_apply]
      nlinarith [sq_nonneg K.re]
    _ ≤ _ := inv_anti₀ hC hIm

private theorem denom_add (s ε y : ℝ) :
    (y:ℂ)+Boundary.denominator s ε 0 = Boundary.denominator s ε y := by
  unfold Boundary.denominator
  push_cast
  ring

private theorem inv_denom_im (s ε y : ℝ) :
    ((Boundary.denominator s ε y)⁻¹).im = Boundary.poisson s ε y := by
  simp [Boundary.denominator,Boundary.poisson,Complex.inv_im,Complex.normSq_apply,
    Complex.mul_im,Complex.mul_re,pow_two]

private theorem weighted_poisson_integrable (N : Measure ℝ)
    (hN : ∀ᵐ y ∂N, 0 ≤ y) (hi : Integrable (fun y : ℝ => (y+1)⁻¹) N)
    (s ε : ℝ) (he : 0 < ε) :
    Integrable (fun y => Boundary.poisson s ε y) N := by
  have h := (released_integral_analytic_reduction N hN hi (timelike_retarded_mem s ε he)).1
  have hI := Complex.imCLM.integrable_comp h
  apply hI.congr
  exact ae_of_all _ (fun y => by
    change (((y:ℂ)+Boundary.denominator s ε 0)⁻¹).im = _
    rw [denom_add,inv_denom_im])

private def atomPole (F s ε : ℝ) : ℝ := F⁻¹*Boundary.poisson s ε 0

private theorem pole_tendsto_zero (F s : ℝ) (hs : 0 < s) :
    Tendsto (atomPole F s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hD : ContinuousAt (fun ε : ℝ => (0-s)^2+ε^2) (0:ℝ) := by fun_prop
  have hDne : (fun ε : ℝ => (0-s)^2+ε^2) 0 ≠ 0 := by
    change (0-s)^2+(0:ℝ)^2 ≠ 0
    exact ne_of_gt (by nlinarith [sq_pos_of_ne_zero hs.ne'])
  have hp : ContinuousAt (fun ε : ℝ => Boundary.poisson s ε 0) 0 :=
    continuousAt_id.div hD hDne
  have hfun : ContinuousAt (atomPole F s) 0 := continuousAt_const.mul hp
  have hEq : atomPole F s 0 = 0 := by simp [atomPole,Boundary.poisson]
  simpa only [hEq] using (hfun.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ)))

private theorem released_lip_im (Q : PositiveShearMeasure) (M F : ℝ) (N : Measure ℝ)
    (hC : ∀ z ∈ retardedDomain, Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
      (clampedComplex Q M z)⁻¹ = ((F:ℂ)*z)⁻¹+∫ y, ((y:ℂ)+z)⁻¹ ∂N)
    (s ε : ℝ) (he : 0 < ε) :
    ((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im =
      atomPole F s ε + ∫ y, Boundary.poisson s ε y ∂N := by
  let z := Boundary.denominator s ε 0
  obtain ⟨hi,h⟩ := hC z (timelike_retarded_mem s ε he)
  have hm := Complex.imCLM.integral_comp_comm hi
  change (∫ y : ℝ, (((y:ℂ)+z)⁻¹).im ∂N) =
    (∫ y : ℝ, ((y:ℂ)+z)⁻¹ ∂N).im at hm
  rw [h,Complex.add_im,← hm]
  simp only [z,denom_add,inv_denom_im]
  unfold atomPole
  rw [mul_inv_rev, ← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add,inv_denom_im,mul_comm]

private theorem poisson_atom_lower (N : Measure ℝ) (s ε : ℝ) (he : 0 < ε)
    (hi : Integrable (fun y => Boundary.poisson s ε y) N) :
    N.real {s}*ε⁻¹ ≤ ∫ y, Boundary.poisson s ε y ∂N := by
  have h := setIntegral_le_integral (s := {s}) hi
    (ae_of_all _ fun y => show 0 ≤ Boundary.poisson s ε y by unfold Boundary.poisson; positivity)
  rw [integral_singleton,smul_eq_mul] at h
  change N.real {s} * (ε/((s-s)^2+ε^2)) ≤ _ at h
  have hEq : ε/((s-s)^2+ε^2) = ε⁻¹ := by
    rw [sub_self,show (0:ℝ)^2 = 0 by norm_num,zero_add]
    field_simp [he.ne']
  rwa [hEq] at h

theorem no_atom_of_lip_tendsto (Q : PositiveShearMeasure) (M F : ℝ) (N : Measure ℝ)
    (hF : 0 < F) (hN : ∀ᵐ y ∂N, 0 ≤ y) (hi : Integrable (fun y : ℝ => (y+1)⁻¹) N)
    (hC : ∀ z ∈ retardedDomain, Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
      (clampedComplex Q M z)⁻¹ = ((F:ℂ)*z)⁻¹+∫ y, ((y:ℂ)+z)⁻¹ ∂N)
    (s L : ℝ)
    (hL : Tendsto (fun ε => ((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im)
      (𝓝[>] (0:ℝ)) (𝓝 L)) :
    N {s} = 0 := by
  have hfinite := weightedTail_locallyFinite N hN hi
  let f := fun ε => ((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have hz : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε => ε*f ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using hz.mul (show Tendsto f (𝓝[>] (0:ℝ)) (𝓝 L) from hL)
  have hBound : ∀ᶠ ε in 𝓝[>] (0:ℝ), N.real {s} ≤ ε*f ε := by
    filter_upwards [he] with ε hε
    have hP := poisson_atom_lower N s ε hε (weighted_poisson_integrable N hN hi s ε hε)
    have hp : 0 ≤ atomPole F s ε := by unfold atomPole Boundary.poisson; positivity
    change _ ≤ ε*((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im
    rw [released_lip_im Q M F N hC s ε hε]
    rw [mul_comm ε]
    apply (div_le_iff₀ hε).mp
    rw [div_eq_mul_inv]
    linarith
  have hzero := le_antisymm (ge_of_tendsto hlim hBound) (ENNReal.toReal_nonneg : 0 ≤ N.real {s})
  exact ((ENNReal.toReal_eq_zero_iff (N {s})).mp hzero).resolve_right (measure_singleton_lt_top.ne)

private theorem poisson_integral_measurable (N : Measure ℝ) [SFinite N] (ε : ℝ) :
    Measurable (fun s : ℝ => ∫ y : ℝ, Boundary.poisson s ε y ∂N) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (show Measurable (fun p : ℝ×ℝ => Boundary.poisson p.1 ε p.2) by
    unfold Boundary.poisson; fun_prop).stronglyMeasurable


/-- In an actual open band, the same positive released measure has no
atoms and has exactly the inverted density on every interior interval. -/
theorem shear_open_band_intervals (Q : PositiveShearMeasure) (M F lo hi : ℝ)
    (hM : 0<M) (hF : 0<F) (N : Measure ℝ) (hR : RetardedPresentation Q M F N)
    (hAc : Q.mu ≪ (volume : Measure ℝ)) (p : ℝ→ℝ) (_hpm : Measurable p)
    (hp : p =ᵐ[volume] spectralDensity Q) (H : OpenBand p lo hi)
    (hLip : ∀ s ∈ Ioo lo hi,
        Tendsto (fun ε : ℝ => clampedComplex Q M (Boundary.denominator s ε 0))
          (𝓝[>] (0:ℝ)) (𝓝 (bandLip p M lo hi s))) :
    (∀ s ∈ Ioo lo hi, N {s} = 0) ∧
      ∀ l r : ℝ, lo < l → l < r → r < hi →
        N.real (Ioc l r) = ∫ s in Ioc l r, bandDensity p M lo hi s := by
  have hN := hR.1
  have hC := hR.2
  have hiN : Integrable (fun t : ℝ => (t+1)⁻¹) N := by
    have h := (hC 1 (Or.inl (by norm_num))).1.re
    refine h.congr (ae_of_all _ fun t=>?_)
    change (((t:ℂ)+1)⁻¹).re=(t+1)⁻¹
    push_cast [←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_inv]
    rfl
  have hfinite := weightedTail_locallyFinite N hN hiN
  let K := bandLip p M lo hi
  have hLipIm (s : ℝ) (hs : s∈Ioo lo hi) :
      Tendsto (fun ε => ((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im)
        (𝓝[>] (0:ℝ)) (𝓝 ((K s)⁻¹).im) := by
    have hK : K s ≠ 0 := pairLip_nonzero p M s (bandRadius lo hi s) hM
      (H.edge_pos.trans hs.1) (H.positive s hs)
    exact Complex.continuous_im.continuousAt.tendsto.comp ((hLip s hs).inv₀ hK)
  have hAtom (s : ℝ) (hs : s ∈ Ioo lo hi) : N {s} = 0 :=
    no_atom_of_lip_tendsto Q M F N hF hN hiN hC s _ (hLipIm s hs)
  refine ⟨hAtom,?_⟩
  intro l r hl hlr hr
  let u := (lo+l)/2
  let v := (hi+r)/2
  have hu' : lo < u := by unfold u; linarith
  have hvl : v < hi := by unfold v; linarith
  have hul : u < l := by unfold u; linarith
  have hrv : r < v := by unfold v; linarith
  obtain ⟨c,hc,hLower⟩ := band_state_compact_lower p lo hi H u v hu' (by linarith) hvl
  let C := (c*(M/(32*Real.pi^2)))⁻¹
  have hsep : 0 < min (l-u) (v-r) := lt_min (sub_pos.mpr hul) (sub_pos.mpr hrv)
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have he' : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε < min (l-u) (v-r) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsep)
  have hPoissonLim (s : ℝ) (hs : s ∈ Ioo lo hi) :
      Tendsto (fun ε : ℝ => ∫ y, Boundary.poisson s ε y ∂N)
        (𝓝[>] (0:ℝ)) (𝓝 ((K s)⁻¹).im) := by
    have hh := (hLipIm s hs).sub (pole_tendsto_zero F s (H.edge_pos.trans hs.1))
    rw [sub_zero] at hh
    exact hh.congr' (he.mono fun ε hε => by
      rw [released_lip_im Q M F N hC s ε hε]
      ring)
  have hInt : Tendsto (fun ε : ℝ => ∫ s in Ioc l r, ∫ y, Boundary.poisson s ε y ∂N)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ s in Ioc l r, ((K s)⁻¹).im)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
    · exact .of_forall (fun ε => (poisson_integral_measurable N ε).aestronglyMeasurable)
    · filter_upwards [he,he'] with ε hε hε'
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc l r) measurableSet_Ioc] with s hs
      have hLocal (y : ℝ) (hy : y ∈ Ioc (s-ε) (s+ε)) : c ≤ y^2*p y := by
        apply hLower y
        obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hε'
        exact ⟨by linarith [hy.1,hs.1],by linarith [hy.2,hs.2]⟩
      have hP : 0 ≤ ∫ y, Boundary.poisson s ε y ∂N := integral_nonneg (by
        intro y; unfold Boundary.poisson; positivity)
      rw [Real.norm_eq_abs,abs_of_nonneg hP]
      have hB := actual_inverse_im_le_of_band Q M p hp hAc s ε c hε hc hM hLocal
      rw [released_lip_im Q M F N hC s ε hε] at hB
      have hp' : 0 ≤ atomPole F s ε := by unfold atomPole Boundary.poisson; positivity
      exact (le_add_of_nonneg_left hp').trans hB
    · exact integrableOn_const (by simp)
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc l r) measurableSet_Ioc] with s hs
      exact hPoissonLim s ⟨hl.trans hs.1,hs.2.trans_lt hr⟩
  have hM_eq := tendsto_nhds_unique (interval_stieltjes_inversion N hN hiN l r hlr
    (hAtom l ⟨hl,hlr.trans hr⟩) (hAtom r ⟨hl.trans hlr,hr⟩)) hInt
  have hI_eq : (∫ s in Ioc l r, bandDensity p M lo hi s) =
      Real.pi⁻¹*(∫ s in Ioc l r, ((K s)⁻¹).im) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc l r) measurableSet_Ioc] with s hs
    have hs' : s ∈ Ioo lo hi := ⟨hl.trans hs.1,hs.2.trans_lt hr⟩
    have hn : Complex.normSq (K s) ≠ 0 := (Complex.normSq_pos.mpr
      (pairLip_nonzero p M s (bandRadius lo hi s) hM (H.edge_pos.trans hs'.1) (H.positive s hs'))).ne'
    have hNorm : -2*(K s).im = clampedPairAbsorption p M s :=
      pairLip_normalization p M s (bandRadius lo hi s)
    unfold bandDensity
    change clampedPairAbsorption p M s/(2*Real.pi*Complex.normSq (K s)) = _
    rw [Complex.inv_im,← hNorm]
    field_simp [Real.pi_ne_zero,hn]
  rw [hI_eq,← hM_eq]
  field_simp [Real.pi_ne_zero]

private theorem restrict_open_band_ext {N V : Measure ℝ} [IsLocallyFiniteMeasure N]
    (lo hi : ℝ) (h : ∀ l r : ℝ, lo < l → l < r → r < hi → N (Ioc l r) = V (Ioc l r)) :
    N.restrict (Ioo lo hi) = V.restrict (Ioo lo hi) := by
  apply Measure.ext_of_Ioc
  intro l r _
  rw [Measure.restrict_apply measurableSet_Ioc,Measure.restrict_apply measurableSet_Ioc]
  let I := {q : ℚ×ℚ // lo < (q.1:ℝ) ∧ (q.2:ℝ) < hi}
  let A (q : I) := Ioc (max l (q.val.1:ℝ)) (min r (q.val.2:ℝ))
  have hU : (⋃ q, A q) = Ioc l r ∩ Ioo lo hi := by
    ext y
    constructor
    · intro hy
      obtain ⟨q,hq⟩ := mem_iUnion.mp hy
      exact ⟨⟨(le_max_left _ _).trans_lt hq.1,hq.2.trans (min_le_left _ _)⟩,
        ⟨q.2.1.trans ((le_max_right _ _).trans_lt hq.1),
          (hq.2.trans (min_le_right _ _)).trans_lt q.2.2⟩⟩
    · rintro ⟨hy,hT⟩
      obtain ⟨j,hj₁,hj₂⟩ := exists_rat_btwn (show lo < y from hT.1)
      obtain ⟨k,hk₁,hk₂⟩ := exists_rat_btwn (show y < hi from hT.2)
      exact mem_iUnion.mpr ⟨⟨(j,k),hj₁,hk₂⟩,⟨max_lt hy.1 hj₂,le_min hy.2 hk₁.le⟩⟩
  have hD : Directed (· ⊆ ·) A := by
    intro p q
    let z : ℚ×ℚ := (min p.val.1 q.val.1,max p.val.2 q.val.2)
    have hp₁ : lo < (p.val.1:ℝ) := p.2.1
    have hq₁ : lo < (q.val.1:ℝ) := q.2.1
    have hp₂ : (p.val.2:ℝ) < hi := p.2.2
    have hq₂ : (q.val.2:ℝ) < hi := q.2.2
    have hz : lo < (z.1:ℝ) ∧ (z.2:ℝ) < hi := by
      unfold z
      rw [Rat.cast_min,Rat.cast_max]
      exact ⟨lt_min hp₁ hq₁,max_lt hp₂ hq₂⟩
    refine ⟨⟨z,hz⟩,?_,?_⟩
    · apply Ioc_subset_Ioc
      · exact max_le_max_left _ (by exact_mod_cast min_le_left p.val.1 q.val.1)
      · exact min_le_min_left _ (by exact_mod_cast le_max_left p.val.2 q.val.2)
    · apply Ioc_subset_Ioc
      · exact max_le_max_left _ (by exact_mod_cast min_le_right p.val.1 q.val.1)
      · exact min_le_min_left _ (by exact_mod_cast le_max_right p.val.2 q.val.2)
  rw [← hU,hD.measure_iUnion,hD.measure_iUnion]
  congr 1
  funext q
  by_cases hEq : max l (q.val.1:ℝ) < min r (q.val.2:ℝ)
  · exact h _ _ (q.2.1.trans_le (le_max_right _ _)) hEq ((min_le_right _ _).trans_lt q.2.2)
  · simp [A,Ioc_eq_empty_of_le (le_of_not_gt hEq)]

private theorem bandLip_measurable (p : ℝ → ℝ) (hp : Measurable p) (M a b : ℝ) :
    Measurable (bandLip p M a b) := by
  let w := weightedSpectralDensity p
  have hw : Measurable w := measurable_id.mul hp
  have hr : Measurable (bandRadius a b) := by unfold bandRadius; fun_prop
  have hc : Measurable (fun x : ℝ×ℝ =>
      PrincipalValue.constantCore x.1 (bandRadius a b x.1) (w x.1) x.2) := by
    unfold PrincipalValue.constantCore PrincipalValue.window
    simp_rw [Set.indicator,Set.mem_ofPred_eq]
    exact (hw.comp measurable_fst).ite (measurableSet_lt (by fun_prop)
      (hr.comp measurable_fst)) measurable_const
  have hv : Measurable (fun s : ℝ => PrincipalValue.principalValue w s (bandRadius a b s)) := by
    unfold PrincipalValue.principalValue
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (((hw.comp measurable_snd).sub hc).div (measurable_snd.sub measurable_fst)).stronglyMeasurable
  have hC := Complex.continuous_ofReal.measurable
  have hi : Measurable (fun s : ℝ => (↑(Real.pi*w s):ℂ)*Complex.I) :=
    (hC.comp (measurable_const.mul hw)).mul measurable_const
  exact ((hC.comp measurable_id).neg.mul measurable_const).mul ((hC.comp hv).add hi)

private theorem bandDensity_measurable (p : ℝ → ℝ) (hp : Measurable p) (M a b : ℝ) :
    Measurable (bandDensity p M a b) := by
  unfold bandDensity clampedPairAbsorption
  have hA : Measurable (fun s : ℝ => 2*Real.pi*(M/(32*Real.pi^2))*s^2*p s) := by fun_prop
  exact hA.div (measurable_const.mul
    (Complex.continuous_normSq.measurable.comp (bandLip_measurable p hp M a b)))

private theorem bandDensity_integrable (p : ℝ → ℝ) (hp : Measurable p) (M lo hi l r : ℝ)
    (hM : 0 < M) (H : OpenBand p lo hi) (hl : lo < l) (hlr : l < r) (hr : r < hi) :
    IntegrableOn (bandDensity p M lo hi) (Ioc l r) ∧
      ∀ᵐ s ∂volume.restrict (Ioc l r), 0 ≤ bandDensity p M lo hi s := by
  obtain ⟨c,hc,hcL⟩ := band_state_compact_lower p lo hi H l r hl hlr hr
  let D := Real.pi*(M/(32*Real.pi^2))*c
  have hD : 0 < D := by unfold D; positivity
  have hB (s : ℝ) (hs : s ∈ Ioc l r) :
      0 ≤ bandDensity p M lo hi s ∧ bandDensity p M lo hi s ≤ D⁻¹/Real.pi := by
    let K := bandLip p M lo hi s
    have hp' : c ≤ s^2*p s := hcL s ⟨hs.1.le,hs.2⟩
    have hn : -2*K.im = 2*Real.pi*(M/(32*Real.pi^2))*s^2*p s :=
      pairLip_normalization p M s (bandRadius lo hi s)
    have hI : D ≤ -K.im := by
      change Real.pi*(M/(32*Real.pi^2))*c ≤ _
      have h := mul_le_mul_of_nonneg_left hp' (show 0 ≤ Real.pi*(M/(32*Real.pi^2)) by positivity)
      nlinarith
    have hpos : 0 < -K.im := hD.trans_le hI
    have hK : K ≠ 0 := by intro h; rw [h,Complex.zero_im] at hpos; linarith
    have hnorm := Complex.normSq_pos.2 hK
    have hEq : bandDensity p M lo hi s = (-K.im/Complex.normSq K)/Real.pi := by
      unfold bandDensity clampedPairAbsorption
      change (2*Real.pi*(M/(32*Real.pi^2))*s^2*p s)/(2*Real.pi*Complex.normSq K) = _
      rw [← hn]
      field_simp [Real.pi_ne_zero,hnorm.ne']
    rw [hEq]
    refine ⟨by positivity,div_le_div_of_nonneg_right ?_ Real.pi_pos.le⟩
    calc
      _ ≤ (-K.im)⁻¹ := by
        rw [div_le_iff₀ hnorm,mul_comm,← div_eq_mul_inv,le_div_iff₀ hpos,Complex.normSq_apply]
        nlinarith [sq_nonneg K.re]
      _ ≤ _ := inv_anti₀ hD hI
  have hAE := (ae_restrict_mem (μ := volume) (s := Ioc l r) measurableSet_Ioc).mono hB
  refine ⟨?_,hAE.mono fun _ h => h.1⟩
  have hconst : Integrable (fun _ : ℝ => D⁻¹/Real.pi) (volume.restrict (Ioc l r)) :=
    integrableOn_const (by simp)
  exact hconst.mono' (bandDensity_measurable p hp M lo hi).aestronglyMeasurable
    (hAE.mono (fun _ h => by rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2))

/-- The optical RN equality on any compactly sampled open physical
band. The same N already representing D is used in every interval. -/
theorem shear_open_band_measure (Q : PositiveShearMeasure) (M F lo hi : ℝ)
    (hM : 0<M) (hF : 0<F) (N : Measure ℝ) (hR : RetardedPresentation Q M F N)
    (hAc : Q.mu ≪ (volume : Measure ℝ)) (p : ℝ→ℝ) (hpm : Measurable p)
    (hp : p =ᵐ[volume] spectralDensity Q) (H : OpenBand p lo hi)
    (hLip : ∀ s ∈ Ioo lo hi,
        Tendsto (fun ε : ℝ => clampedComplex Q M (Boundary.denominator s ε 0))
          (𝓝[>] (0:ℝ)) (𝓝 (bandLip p M lo hi s))) :
    (∀ s ∈ Ioo lo hi, N {s} = 0) ∧
    N.restrict (Ioo lo hi) =
      (volume.restrict (Ioo lo hi)).withDensity (fun s => ENNReal.ofReal (bandDensity p M lo hi s)) := by
  obtain ⟨hAt,hInt⟩ := shear_open_band_intervals Q M F lo hi hM hF N hR hAc p hpm hp H hLip
  have hiN : Integrable (fun t : ℝ => (t+1)⁻¹) N := by
    have h := (hR.2 1 (Or.inl (by norm_num))).1.re
    refine h.congr (ae_of_all _ fun t=>?_)
    change (((t:ℂ)+1)⁻¹).re=(t+1)⁻¹
    push_cast [←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_inv]
    rfl
  have hfinite := weightedTail_locallyFinite N hR.1 hiN
  let V := volume.withDensity (fun s => ENNReal.ofReal (bandDensity p M lo hi s))
  have hV (l r : ℝ) (hl : lo < l) (hlr : l < r) (hr : r < hi) : N (Ioc l r) = V (Ioc l r) := by
    have hI := bandDensity_integrable p hpm M lo hi l r hM H hl hlr hr
    unfold V
    rw [withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hI.1 hI.2,← hInt l r hl hlr hr]
    exact (ENNReal.ofReal_toReal (measure_Ioc_lt_top.ne)).symm
  refine ⟨hAt,?_⟩
  rw [restrict_open_band_ext lo hi hV]
  exact restrict_withDensity measurableSet_Ioo _

#print axioms shear_open_band_intervals
#print axioms shear_open_band_measure

end
end SAQG.Full.Dynamics.ShearOpticalGeneric
