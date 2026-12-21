import Release.Section33ActualReleasedMoments
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Uniform short-scale bounds for the literal clamped density are a
consequence of actual physical finite-load aperture and the two exact
representations of its high lip. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
open Set Filter MeasureTheory Complex
open scoped Topology ENNReal
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.RecordBandOptics
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredAllTimelike
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.MeasuredRealBoundary
open SAQG.Release.FirstBandOpeningBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
theorem actual_clamped_regular_on_positive (S : SpectralPort ι) (x a b : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) :
    ContinuousOn (clampedRepresentative S x a b) (Ioi 0) := by
  intro s hs
  let p := clampedRepresentative S x a b
  let l := s/2
  let r := 2*s
  have s0 : 0<s := hs
  have l0 : 0<l := by unfold l; positivity
  obtain ⟨L,hL⟩ := (MeasuredFullOptical.actual_measured_weighted_regular S x a b hx ha hb hv hd l r l0).2
  have W : ContinuousAt (weightedSpectralDensity p) s :=
    (hL.continuousOn s (by unfold l r; exact ⟨by linarith,by linarith⟩)).continuousAt
      (Icc_mem_nhds (by unfold l; linarith) (by unfold r; linarith))
  have V : ContinuousAt (fun y : ℝ=>weightedSpectralDensity p y/y) s :=
    W.div continuousAt_id s0.ne'
  refine (V.congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds s0] with y hy
  have y0 : 0<y := hy
  change y*p y/y=p y
  field_simp [y0.ne']

theorem actual_clamped_vanishes_through_edge (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) :
    ∀ y≤4*lowest S x, clampedRepresentative S x a b y=0 := by
  let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
  let p := clampedRepresentative S x a b
  let d := actualClampedDensityENNReal S x a b
  let lo := 4*lowest S x
  have lo0 : 0<lo := by
    unfold lo
    rw [lowest_eq S x hx]
    positivity [(loadedPort S x hx).positive (firstIndex S x hx)]
  have hM : Q.mu=volume.withDensity d := actual_mixed_measure_density S x a b δ hx hδ hg
  have hs : ∀ᵐ z ∂Q.mu, lo<z := actual_lowest_support S x a b δ hx hδ hg
  rw [hM,ae_withDensity_iff (actualClampedDensity_measurable S x a b)] at hs
  have ha0 : p =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 lo)] fun _=>0 := by
    filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy hyR
    have Y : y∈Ioo (0:ℝ) lo := hyR
    have h : d y=0 := by by_contra H; exact (not_lt_of_ge Y.2.le) (hy H)
    show (d y).toReal=0
    rw [h,ENNReal.toReal_zero]
  have hC : ContinuousOn p (Ioi 0) := actual_clamped_regular_on_positive S x a b hx ha hb hv hd
  have eq : EqOn p (fun _=>0) (Ioo 0 lo) :=
    Measure.eqOn_open_of_ae_eq ha0 isOpen_Ioo (hC.mono (fun _ h=>h.1)) continuousOn_const
  have eq0 : p lo=0 := by
    have self : lo∈closure (Ioo 0 lo) := by rw [closure_Ioo lo0.ne]; exact ⟨lo0.le,le_rfl⟩
    have non : NeBot (𝓝[Ioo 0 lo] lo) := mem_closure_iff_nhdsWithin_neBot.mp self
    have L : Tendsto p (𝓝[Ioo 0 lo] lo) (𝓝 (p lo)) :=
      ((hC lo lo0).continuousAt (Ioi_mem_nhds lo0)).tendsto.mono_left nhdsWithin_le_nhds
    have R : Tendsto p (𝓝[Ioo 0 lo] lo) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [show ∀ᶠ y in 𝓝[Ioo 0 lo] lo,y∈Ioo 0 lo from self_mem_nhdsWithin] with y hy
      exact (eq hy).symm
    exact tendsto_nhds_unique L R
  intro y hy
  change p y=0
  rcases le_or_gt y 0 with y0|y0
  · change (d y).toReal=0
    unfold d actualClampedDensityENNReal
    have z : ∀ ξ : ResolvedPair, physicalPairDensity y ξ=0 := fun ξ => by
      unfold physicalPairDensity
      exact ite_eq_right (not_lt_of_ge (y0.trans (sq_nonneg _)))
    simp only [z,lintegral_zero,ENNReal.toReal_zero]
  · by_cases H : y=lo
    · rwa [H]
    · exact eq ⟨y0,(show y≤lo from hy).lt_of_ne H⟩

theorem actual_clamped_high_density_pointwise (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S))
    (hlo : 4*lowest S x<s) (hhi : 16*MixedKernelLog.ceilingMass S (x+a+b)<s) :
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    clampedRepresentative S x a b s = highDensity U (actualSamples S x a b) s := by
  intro U
  let p := clampedRepresentative S x a b
  let lo := 4*lowest S x
  let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
  let c := Real.pi*(M/(32*Real.pi^2))
  have c0 : 0<c := by unfold c; positivity
  have U0 : 0<U := by
    have A : 0≤∑ i,S.mass i^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
    unfold U MixedKernelLog.ceilingMass
    linarith
  have s0 : 0<s := by change 16*U<s at hhi; linarith
  have K : fixedLip p M lo s = fullLip Q (actualSamples S x a b) U M s :=
    (actual_fixed_cut_matches_high S M x a b δ s hM hx ha hb hδ hg hv hd hlo hhi).1
  have H : -2*(fixedLip p M lo s).im = clampedPairAbsorption p M s :=
    pairLip_normalization p M s ((s-lo)/2)
  rw [K,fullLip_imaginary_exact Q (actualSamples S x a b) U M s s0.ne'] at H
  unfold clampedPairAbsorption at H
  have T : 2*c*highWeight U (actualSamples S x a b) s = (2*c)*(s^2*p s) := by unfold c; linarith only [H]
  have T' : highWeight U (actualSamples S x a b) s=s^2*p s := mul_left_cancel₀ (by positivity : 2*c≠0) T
  change p s=highWeight U (actualSamples S x a b) s/s^2
  rw [T']
  field_simp [s0.ne']

#print axioms actual_clamped_regular_on_positive
#print axioms actual_clamped_vanishes_through_edge
#print axioms actual_clamped_high_density_pointwise
end SAQG.Release.Section33
