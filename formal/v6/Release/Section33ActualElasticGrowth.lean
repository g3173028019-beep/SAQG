import Release.Section33ActualElasticHolder
import Release.Section33ElasticHighPVHolder
import Release.Section33ActualElasticSquareFinal

/-! Original positive elastic continuum and real spin-two growth on
the same released physical spectrum. The middle scaled PV integral
is controlled by true half-Hölder subtraction plus the absolute tail,
rather than taking a high-energy derivative as a new premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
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

theorem original_actual_elastic_total_weight_in_density (S : SpectralPort ι)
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
    (∫ y,squareCutWeight S F M x a b y)=(∫ y,g y^2 ∂N) := by
  intro Q F p lo g
  let n := halfDensity p M lo
  let μ := (volume : Measure ℝ).restrict (Ioi lo)
  let w := squareCutWeight S F M x a b
  have nM : Measurable (fun s : ℝ=>ENNReal.ofReal (n s)) := ENNReal.measurable_ofReal.comp
    (halfDensity_measurable p (actualClampedDensity_measurable S x a b).ennreal_toReal M lo)
  have nn : ∀ᵐ y ∂μ,0≤n y :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (fun s hs=>
      (actual_halfDensity_pos S M x a b δ s hM hx ha hb hδ hg hv hd hs).le)
  have D : N=μ.withDensity (fun s=>ENNReal.ofReal (n s)) := hSupp.symm.trans
    (actual_released_halfLine S M x a b δ hM hx ha hb hδ hg hv hd N hN)
  rw [D,integral_withDensity_eq_integral_toReal_smul (μ := μ) nM
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top) (fun y : ℝ=>g y^2)]
  have E : (∫ y,w y ∂μ)=(∫ y,(ENNReal.ofReal (n y)).toReal • g y^2 ∂μ) := by
    apply integral_congr_ae
    filter_upwards [nn] with y hy
    rw [ENNReal.toReal_ofReal hy]
    change g y*(g y*n y)=n y*(g y)^2
    ring
  change (∫ y,w y)=_
  rw [←E,←integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (ae_of_all _ fun y=>by
    by_cases hy : y∈Ioi lo
    · exact (indicator_of_mem hy _).symm
    · rw [indicator_of_notMem hy]
      exact (actual_cut_combination_zero_below S F M x a b y (le_of_not_gt hy)).2)

theorem original_actual_elastic_real_growth (S : SpectralPort ι)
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
    let G₀ := ∫ y,g y^2 ∂N
    Tendsto (fun s=>(spinTwo w F s).re/s^5) atTop (𝓝 (-G₀/(1920*Real.pi*F^2))) ∧
      (∀ᶠ s : ℝ in atTop, ¬ ‖1+2*I*spinTwo w F s‖≤1) := by
  intro Q F p lo g w G₀
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hδ hg).1
  have hm : Measurable w := actual_squareCutWeight_measurable S F M x a b
  have hw : Integrable w := (original_actual_cut_moments_absolute S M x a b δ hM hx ha hb hδ hg hv hd).2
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
  have small : Tendsto (fun s : ℝ=>s*(D/s^4)) atTop (𝓝 0) := by
    have V : Tendsto (fun s : ℝ=>D/s^3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (3:ℕ)≠0))
    refine V.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    field_simp [hs.ne']
  have P := high_energy_pv_of_quartic_half_holder w (fun s=>D/s^4) 1 (by norm_num)
    hw hm hT near small
  have E : (∫ y,w y)=G₀ :=
    original_actual_elastic_total_weight_in_density S M x a b δ hM hx ha hb hδ hg hv hd N hN hSupp
  have L : Tendsto (fun s=>(spinTwo w F s).re/s^5) atTop (𝓝 (-G₀/(1920*Real.pi*F^2))) := by
    rw [←E]
    refine (P.div_const (1920*Real.pi*F^2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s s0
    simp only [spinTwo,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
      Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero]
    have d0 : 1920*Real.pi*F^2≠0 := by positivity
    field_simp [d0,s0.ne']
  have Pos : 0<G₀ := (original_actual_elastic_square_strict S M x a b δ hM hx ha hb hδ hg hv hd N hN hSupp).2.2
  refine ⟨L,?_⟩
  rw [neg_div] at L
  exact Scattering.growth_exits_disk _ _ (by positivity : 0<G₀/(1920*Real.pi*F^2)) L

#print axioms original_actual_elastic_total_weight_in_density
#print axioms original_actual_elastic_real_growth
end SAQG.Release.Section33
