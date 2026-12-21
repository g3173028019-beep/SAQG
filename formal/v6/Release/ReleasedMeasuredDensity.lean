import Release.ReleasedAnalyticIdentity
import Release.ReleasedIntervalInversion
import Release.ReleasedHighStrip
import Mathlib.Tactic

/-! Actual measure identification on the high energy interval:
retarded inverse, exact Poisson regularization, no atoms, and interval
Stieltjes inversion. The released spectral law below the verified
high interval need not have any density. -/
namespace SAQG.Release.ReleasedMeasuredDensity
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open SAQG.Release.ReleasedAnalyticIdentity SAQG.Release.ReleasedIntervalInversion
open SAQG.Release.ReleasedHighStrip
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 900000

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

private theorem no_atom_of_lip_tendsto (Q : PositiveShearMeasure) (M F : ℝ) (N : Measure ℝ)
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

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Formula on every actual high energy interval, for the very same
positive measure constructed by finite quadrature and the compact limit. -/
theorem physical_released_high_intervals (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia Q M
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    let K := fullLip Q (actualSamples S x a b) U M
    ∃ N : Measure ℝ, (∀ᵐ y ∂N, 4*δ ≤ y) ∧
      (∀ z ∈ retardedDomain, Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
        (clampedComplex Q M z)⁻¹ = ((F:ℂ)*z)⁻¹+∫ y, ((y:ℂ)+z)⁻¹ ∂N) ∧
      (∀ y > 16*U, N {y} = 0) ∧
      ∀ l r : ℝ, 16*U < l → l < r →
        N.real (Ioc l r) = ∫ s in Ioc l r,
          highClampedAbsorption S M x a b s / (2*Real.pi*Complex.normSq (K s)) := by
  intro Q F U K
  obtain ⟨N,hgap,hTail,hC⟩ := released_actual_retarded S M x a b δ hM hx ha hb hd hg
  have hN : ∀ᵐ y ∂N, 0 ≤ y := hgap.mono fun _ h => (by positivity : 0 ≤ 4*δ).trans h
  have hi := hTail 1 zero_lt_one
  have hF : 0 < F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg).1
  have hU : 0 < U := by
    have hsum : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold U MixedKernelLog.ceilingMass
    linarith
  have hfinite := weightedTail_locallyFinite N hN hi
  have hLip (s : ℝ) (hs : 16*U < s) :
      Tendsto (fun ε => ((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im)
        (𝓝[>] (0:ℝ)) (𝓝 ((K s)⁻¹).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp
      ((physical_inverse_high_lowerLip S M x a b δ s hM hx ha hb hd hg hs).2.1)
  have hAtom (s : ℝ) (hs : 16*U < s) : N {s} = 0 :=
    no_atom_of_lip_tendsto Q M F N hF hN hi hC s _ (hLip s hs)
  refine ⟨N,hgap,hC,hAtom,?_⟩
  intro l r hl hlr
  have hr : 16*U < r := hl.trans hlr
  let C := (2*(a*b)*(M/(32*Real.pi^2)))⁻¹
  have hl' : 0 < l-8*U := by linarith
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have he' : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε < l-8*U :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hl')
  have hPoissonLim (s : ℝ) (hs : 16*U < s) :
      Tendsto (fun ε : ℝ => ∫ y, Boundary.poisson s ε y ∂N)
        (𝓝[>] (0:ℝ)) (𝓝 ((K s)⁻¹).im) := by
    have hs' : 0 < s := by linarith
    have hh := (hLip s hs).sub (pole_tendsto_zero F s hs')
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
      have hstrip : 8*U < s-ε := by
        have hls := hs.1
        linarith
      have hP : 0 ≤ ∫ y, Boundary.poisson s ε y ∂N := integral_nonneg (by
        intro y; unfold Boundary.poisson; positivity)
      rw [Real.norm_eq_abs,abs_of_nonneg hP]
      have hB := (physical_inverse_im_strip_bound S M x a b δ s ε hM hx ha hb hd hg hε hstrip).2
      change ((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im ≤ C at hB
      rw [released_lip_im Q M F N hC s ε hε] at hB
      have hp : 0 ≤ atomPole F s ε := by unfold atomPole Boundary.poisson; positivity
      linarith
    · exact integrableOn_const (by simp)
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc l r) measurableSet_Ioc] with s hs
      exact hPoissonLim s (hl.trans hs.1)
  have hM_eq := tendsto_nhds_unique (interval_stieltjes_inversion N hN hi l r hlr
    (hAtom l hl) (hAtom r hr)) hInt
  have hI_eq : (∫ s in Ioc l r,
      highClampedAbsorption S M x a b s/(2*Real.pi*Complex.normSq (K s))) =
      Real.pi⁻¹*(∫ s in Ioc l r, ((K s)⁻¹).im) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc l r) measurableSet_Ioc] with s hs
    have hh := physical_inverse_high_lowerLip S M x a b δ s hM hx ha hb hd hg (hl.trans hs.1)
    have hhEq := hh.2.2
    change ((K s)⁻¹).im = highClampedAbsorption S M x a b s /
      (2*Complex.normSq (K s)) at hhEq
    rw [hhEq]
    have hn : Complex.normSq (K s) ≠ 0 := (Complex.normSq_pos.mpr hh.1).ne'
    field_simp [Real.pi_ne_zero,hn]
  rw [hI_eq,← hM_eq]
  field_simp [Real.pi_ne_zero]

private theorem measures_restrict_high_ext {N V : Measure ℝ} [IsLocallyFiniteMeasure N]
    (T : ℝ) (h : ∀ l r : ℝ, T < l → l < r → N (Ioc l r) = V (Ioc l r)) :
    N.restrict (Ioi T) = V.restrict (Ioi T) := by
  apply Measure.ext_of_Ioc
  intro l r _
  rw [Measure.restrict_apply measurableSet_Ioc,Measure.restrict_apply measurableSet_Ioc]
  let A (q : {q : ℚ // T < (q:ℝ)}) := Ioc (max l (q:ℝ)) r
  have hU : (⋃ q, A q) = Ioc l r ∩ Ioi T := by
    ext y
    constructor
    · intro hy
      obtain ⟨q,hq⟩ := mem_iUnion.mp hy
      exact ⟨⟨(le_max_left _ _).trans_lt hq.1,hq.2⟩,
        q.2.trans ((le_max_right _ _).trans_lt hq.1)⟩
    · rintro ⟨hy,hT⟩
      obtain ⟨q,hqL,hqR⟩ := exists_rat_btwn (show T < y from hT)
      exact mem_iUnion.mpr ⟨⟨q,hqL⟩,⟨max_lt hy.1 hqR,hy.2⟩⟩
  have hD : Directed (· ⊆ ·) A := by
    intro p q
    by_cases hle : p.val ≤ q.val
    · refine ⟨p,subset_rfl,Ioc_subset_Ioc_left (max_le_max_left _ (by exact_mod_cast hle))⟩
    · have hle' := le_of_not_ge hle
      refine ⟨q,Ioc_subset_Ioc_left (max_le_max_left _ (by exact_mod_cast hle')),subset_rfl⟩
  rw [← hU,hD.measure_iUnion,hD.measure_iUnion]
  congr 1
  funext q
  by_cases hEq : max l (q:ℝ) < r
  · exact h _ _ (q.2.trans_le (le_max_right _ _)) hEq
  · simp [A,Ioc_eq_empty_of_le (le_of_not_gt hEq)]

private theorem releasedLip_measurable (Q : PositiveShearMeasure) (μ : Measure ResolvedPair)
    [SFinite μ] (U M : ℝ) : Measurable (fullLip Q μ U M) := by
  have hQ := Q.finite
  have hfirst : Measurable (fun s : ℝ => ∫ y in Iic (8*U), y/(y-s) ∂Q.mu) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (show Measurable (fun p : ℝ×ℝ => p.2/(p.2-p.1)) by fun_prop).stronglyMeasurable
  let w := highPVWeight U μ
  have hw : Measurable w := (highWeight_measurable U μ).div measurable_id
  have hc : Measurable (fun p : ℝ×ℝ => PrincipalValue.constantCore p.1 (p.1/2) (w p.1) p.2) := by
    unfold PrincipalValue.constantCore PrincipalValue.window
    simp_rw [Set.indicator,Set.mem_ofPred_eq]
    exact (hw.comp measurable_fst).ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
  have hpv : Measurable (fun s : ℝ => PrincipalValue.principalValue w s (s/2)) := by
    unfold PrincipalValue.principalValue
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (((hw.comp measurable_snd).sub hc).div (measurable_snd.sub measurable_fst)).stronglyMeasurable
  have hi : Measurable (fun s : ℝ => (↑(Real.pi*w s):ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hw)).mul measurable_const
  have hsum := ((Complex.continuous_ofReal.measurable.comp hfirst).add
    (Complex.continuous_ofReal.measurable.comp hpv)).add hi
  exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_id).neg).mul hsum

/-- The actual positive released measure is absolutely continuous on the
entire verified high interval, with the precise optical normalization. -/
theorem physical_released_high_measure (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia Q M
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    let K := fullLip Q (actualSamples S x a b) U M
    let n := fun s => highClampedAbsorption S M x a b s/(2*Real.pi*Complex.normSq (K s))
    ∃ N : Measure ℝ, (∀ᵐ y ∂N, 4*δ ≤ y) ∧
      (∀ z ∈ retardedDomain, Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
        (clampedComplex Q M z)⁻¹ = ((F:ℂ)*z)⁻¹+∫ y, ((y:ℂ)+z)⁻¹ ∂N) ∧
      N.restrict (Ioi (16*U)) =
        (volume.restrict (Ioi (16*U))).withDensity (fun s => ENNReal.ofReal (n s)) := by
  intro Q F U K n
  obtain ⟨N,hgap,hC,hAtom,hEq⟩ := physical_released_high_intervals S M x a b δ hM hx ha hb hd hg
  have hN : ∀ᵐ y ∂N, 0 ≤ y := hgap.mono fun _ h => (by positivity : 0 ≤ 4*δ).trans h
  have hi : Integrable (fun y : ℝ => (y+1)⁻¹) N := by
    have hi' := (hC 1 (Or.inl (show 0 < (1:ℂ).re by norm_num))).1
    apply (Complex.reCLM.integrable_comp hi').congr
    exact ae_of_all _ fun t => by simp [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_inv]
  have hfinite := weightedTail_locallyFinite N hN hi
  let V := volume.withDensity (fun s => ENNReal.ofReal (n s))
  have hn : Measurable n := by
    have hK : Measurable K := releasedLip_measurable Q (actualSamples S x a b) U M
    have hR : Measurable (highClampedAbsorption S M x a b) :=
      measurable_const.mul (highWeight_measurable U (actualSamples S x a b))
    exact hR.div (measurable_const.mul (Complex.continuous_normSq.measurable.comp hK))
  have hU : 0 < U := by
    have hsum : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold U MixedKernelLog.ceilingMass
    linarith
  let C := (2*(a*b)*(M/(32*Real.pi^2)))⁻¹
  have hnB (s : ℝ) (hs : 16*U < s) : 0 ≤ n s ∧ n s ≤ C/Real.pi := by
    have hh := physical_inverse_high_lowerLip S M x a b δ s hM hx ha hb hd hg hs
    have him : Tendsto (fun ε => ((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im)
        (𝓝[>] (0:ℝ)) (𝓝 ((K s)⁻¹).im) := Complex.continuous_im.continuousAt.tendsto.comp hh.2.1
    have he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
    have he' : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε < s-8*U :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
    have hB : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
        0 ≤ ((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im ∧
          ((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im ≤ C := by
      filter_upwards [he,he'] with ε hε hε'
      exact physical_inverse_im_strip_bound S M x a b δ s ε hM hx ha hb hd hg hε (by linarith)
    have hp := ge_of_tendsto him (hB.mono (fun _ h => h.1))
    have hb' := le_of_tendsto him (hB.mono (fun _ h => h.2))
    have hEq' : n s = ((K s)⁻¹).im/Real.pi := by
      have hhEq := hh.2.2
      change ((K s)⁻¹).im = highClampedAbsorption S M x a b s /
      (2*Complex.normSq (K s)) at hhEq
      rw [hhEq]
      unfold n
      have hZ : Complex.normSq (K s) ≠ 0 := (Complex.normSq_pos.mpr hh.1).ne'
      field_simp [Real.pi_ne_zero,hZ]
    rw [hEq']
    exact ⟨div_nonneg hp Real.pi_pos.le,div_le_div_of_nonneg_right hb' Real.pi_pos.le⟩
  have hEV (l r : ℝ) (hl : 16*U < l) (hlr : l < r) : N (Ioc l r) = V (Ioc l r) := by
    have hB : ∀ᵐ s ∂volume.restrict (Ioc l r), 0 ≤ n s ∧ n s ≤ C/Real.pi :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => hnB _ (hl.trans hs.1)
    have hnI : IntegrableOn n (Ioc l r) := by
      change Integrable n (volume.restrict (Ioc l r))
      have hconst : Integrable (fun _ : ℝ => C/Real.pi) (volume.restrict (Ioc l r)) :=
        integrableOn_const (by simp)
      exact hconst.mono' hn.aestronglyMeasurable
        (hB.mono fun _ h => by
          rw [Real.norm_eq_abs,abs_of_nonneg h.1]
          exact h.2)
    unfold V
    rw [withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hnI (hB.mono fun _ h => h.1), ← hEq l r hl hlr]
    exact (ENNReal.ofReal_toReal (measure_Ioc_lt_top.ne)).symm
  refine ⟨N,hgap,hC,?_⟩
  rw [measures_restrict_high_ext _ hEV]
  exact restrict_withDensity measurableSet_Ioi _

#print axioms physical_released_high_measure
#print axioms weighted_poisson_integrable
#print axioms released_lip_im
#print axioms no_atom_of_lip_tendsto
#print axioms physical_released_high_intervals

end
end SAQG.Release.ReleasedMeasuredDensity
