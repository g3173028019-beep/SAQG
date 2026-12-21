import Release.HalfLineOpticalEnds
import Release.MeasuredOpeningLip
import Release.AllBandRegularity

/-! The true lowest optical edge has a nonzero positive unmatched
resolvent U on approach from the cut. This is a direct linear spectral
input to the conditional cubic tidal readout, not crossed dynamics. -/
namespace SAQG.Release.RecordBandEdge
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.HalfLineOpticalEnds
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.MeasuredTimelike
open SAQG.Release.MeasuredAllTimelike SAQG.Release.AllBandRegularity
open SAQG.Release.MeasuredOpeningLip SAQG.Release.ReleasedThresholdEdge
open SAQG.Release.FirstBandOpeningBound
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

/-- Retain the exact weighted integral in the controlled vertical
lower limit, rather than just its sign. -/
theorem literal_edge_trace (P : PositiveShearMeasure) (M s : ℝ)
    (hs : 0 < s) (hSupport : ∀ᵐ y ∂P.mu, s < y)
    (hEdge : Integrable (fun y : ℝ => y/(y-s)) P.mu) :
    Tendsto (fun ε : ℝ => clampedComplex P M (Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ))
      (𝓝 ((-s*(M/(32*Real.pi^2))*(∫ y : ℝ, y/(y-s) ∂P.mu):ℝ):ℂ)) := by
  let f := fun y : ℝ => y/(y-s)
  let v (ε y : ℝ) : ℂ := (y:ℂ)/Boundary.denominator s ε y
  have hDom : Tendsto (fun ε : ℝ => ∫ y : ℝ, v ε y ∂P.mu)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y : ℝ, (f y:ℂ) ∂P.mu)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := f)
    · exact .of_forall fun ε =>
        (show Measurable (v ε) by unfold v Boundary.denominator; fun_prop).aestronglyMeasurable
    · apply Eventually.of_forall
      intro ε
      filter_upwards [hSupport] with y hy
      have ht : 0 < y := hs.trans hy
      have hyS : 0 < y-s := sub_pos.mpr hy
      unfold v f
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
      apply div_le_div_of_nonneg_left ht.le hyS
      have hb := Complex.abs_re_le_norm (Boundary.denominator s ε y)
      simpa [Boundary.denominator,Complex.mul_re,abs_of_pos hyS] using hb
    · exact hEdge
    · filter_upwards [hSupport] with y hy
      have hD : ContinuousAt (fun ε : ℝ => Boundary.denominator s ε y) 0 := by
        unfold Boundary.denominator
        fun_prop
      have hne : Boundary.denominator s 0 y ≠ 0 := by
        simp [Boundary.denominator]
        exact_mod_cast (sub_pos.mpr hy).ne'
      have hh : ContinuousAt (v · y) 0 := continuousAt_const.div hD hne
      have hEq : v 0 y = (f y:ℂ) := by
        simp [v,f,Boundary.denominator,Complex.ofReal_div]
      simpa only [hEq] using (hh.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ)))
  have hD : Tendsto (fun ε : ℝ => Boundary.denominator s ε 0) (𝓝[>] (0:ℝ)) (𝓝 (-(s:ℂ))) := by
    have h : ContinuousAt (fun ε : ℝ => Boundary.denominator s ε 0) 0 := by
      unfold Boundary.denominator; fun_prop
    simpa [Boundary.denominator] using h.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ))
  let c := M/(32*Real.pi^2)
  have ht := (hD.const_mul (c:ℂ)).mul hDom
  rw [integral_complex_ofReal] at ht
  have hEq : (c:ℂ)*(-(s:ℂ))*(↑(∫ y : ℝ, f y ∂P.mu):ℂ) =
      ((-s*c*(∫ y : ℝ, f y ∂P.mu):ℝ):ℂ) := by
    push_cast
    ring
  rw [hEq] at ht
  refine ht.congr' (.of_forall fun ε => ?_)
  let z := Boundary.denominator s ε 0
  change (c:ℂ)*z*(∫ y, v ε y ∂P.mu) =
    (c:ℂ)*(∫ y, z*((y:ℂ)/((y:ℂ)+z)) ∂P.mu)
  rw [integral_const_mul,← mul_assoc]
  congr 1
  unfold v z
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    unfold Boundary.denominator
    push_cast
    ring

theorem literal_edge_strict_massless (P : PositiveShearMeasure) (M s : ℝ)
    (hM : 0 < M) (hs : 0 < s) (hMass : P.mu ≠ 0)
    (hSupport : ∀ᵐ y ∂P.mu, s < y) (hEdge : Integrable (fun y : ℝ => y/(y-s)) P.mu) :
    -s*(M/(32*Real.pi^2))*(∫ y : ℝ, y/(y-s) ∂P.mu) <
      -(SAQG.Release.MixedInverse.physicalInertia P M)*s := by
  let f (y : ℝ) := y/(y-s)-1
  have hPfin : IsFiniteMeasure P.mu := P.finite
  have hi : Integrable f P.mu := hEdge.sub (integrable_const 1)
  have hfpos : ∀ᵐ y ∂P.mu, 0 < f y := by
    filter_upwards [hSupport] with y hy
    exact sub_pos.mpr ((lt_div_iff₀ (sub_pos.mpr hy)).mpr (by linarith))
  have hS : Function.support f =ᵐ[P.mu] univ := by
    filter_upwards [hfpos] with t ht
    simp [Function.mem_support,ht.ne']
  have hPos : 0 < ∫ y : ℝ, f y ∂P.mu :=
    (integral_pos_iff_support_of_nonneg_ae (hfpos.mono (fun _ h => h.le)) hi).2
      (by rw [measure_congr hS]; exact Measure.measure_univ_pos.2 hMass)
  unfold f at hPos
  rw [integral_sub hEdge (integrable_const 1),integral_const,smul_eq_mul,mul_one] at hPos
  unfold SAQG.Release.MixedInverse.physicalInertia
  have H := mul_lt_mul_of_neg_left (sub_pos.mp hPos)
    (show -s*(M/(32*Real.pi^2)) < 0 from mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (by positivity))
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Along the actual optical cut the limiting clamped K is strictly
below the massless comparison -Fs₀. Consequently H(s₀)>1 and the real
unmatched resolvent is strictly positive at the first opening. -/
theorem actual_fixed_edge_below_massless (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i)
    (hd : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := SAQG.Release.MixedInverse.physicalInertia Q M
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    ∃ K0 : ℝ, K0 < -F*lo ∧
      Tendsto (fun h : ℝ => fixedLip p M lo (lo+h)) (𝓝[>] (0:ℝ)) (𝓝 (K0:ℂ)) := by
  intro Q F p lo
  let r := lo/8
  let w := weightedSpectralDensity p
  have hlo : 0 < lo := by
    unfold lo
    rw [lowest_eq S x hx]
    positivity [(loadedPort S x hx).positive (firstIndex S x hx)]
  have hr : 0 < r := by unfold r; positivity
  have hleft : 0 < lo-2*r := by unfold r; linarith
  obtain ⟨L,hL⟩ := (MeasuredFullOptical.actual_measured_weighted_regular S x a b hx ha hb hv hd
    (lo-2*r) (lo+2*r) hleft).2
  have hwn : ContinuousAt w lo := by
    apply (hL.continuousOn lo ⟨by linarith,by linarith⟩).continuousAt
    exact Icc_mem_nhds (by linarith) (by linarith)
  have hS0 : Tendsto (fun h : ℝ => lo+h) (𝓝 (0:ℝ)) (𝓝 lo) := by
    simpa only [add_zero] using (show ContinuousAt (fun h : ℝ => lo+h) 0 by fun_prop).tendsto
  have hs0 := hS0.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ))
  have hw := hwn.tendsto.comp hs0
  obtain ⟨Ks,_,hKd,_⟩ := halfLine_first_edge S B M x a b δ hM hx ha hb hδ hg hv hd
  have hIm0 : Tendsto (fun h : ℝ => (fixedLip p M lo (lo+h)).im) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_im] using Complex.continuous_im.continuousAt.tendsto.comp hKd
  let c := Real.pi*(M/(32*Real.pi^2))
  have hc : 0 < c := by unfold c; positivity
  have hEq (h : ℝ) : (fixedLip p M lo (lo+h)).im = -c*(lo+h)*w (lo+h) := by
    have H := pairLip_normalization p M (lo+h) (((lo+h)-lo)/2)
    change -2*(fixedLip p M lo (lo+h)).im = clampedPairAbsorption p M (lo+h) at H
    unfold clampedPairAbsorption at H
    unfold c w weightedSpectralDensity
    linarith only [H]
  have hIm1 : Tendsto (fun h : ℝ => (fixedLip p M lo (lo+h)).im)
      (𝓝[>] (0:ℝ)) (𝓝 (-c*lo*w lo)) :=
    ((hs0.const_mul (-c)).mul hw).congr' (.of_forall fun h => (hEq h).symm)
  have hNB : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hw0 : w lo = 0 := (mul_eq_zero.mp (tendsto_nhds_unique hIm0 hIm1).symm).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr hc.ne') hlo.ne')
  have hpM : Measurable p := (actualClampedDensity_measurable S x a b).ennreal_toReal
  have hp : p =ᵐ[volume] spectralDensity Q := actual_mixed_density_representative S x a b δ hx hδ hg
  have hSupp : ∀ᵐ y ∂Q.mu, lo < y := actual_lowest_support S x a b δ hx hδ hg
  obtain ⟨K1,_,hAt,hMoving⟩ := actual_moving_pair_lip_edge S M x a b δ lo r hM hx ha hb hδ hg
    hlo hr p hpM L hw0 hL hp hSupp
  have hEdgeBound : ∀ᵐ y ∂volume.restrict (Ioo lo (lo+r)), y*p y ≤ (L:ℝ)*(y-lo) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo]
      with y (hy : y ∈ Ioo lo (lo+r))
    have hyJ : y ∈ Icc (lo-2*r) (lo+2*r) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have H := hL.dist_le_mul y hyJ lo ⟨by linarith,by linarith⟩
    rw [Real.dist_eq,Real.dist_eq] at H
    change |w y-w lo| ≤ (L:ℝ)*|y-lo| at H
    rw [hw0,sub_zero,abs_of_pos (sub_pos.mpr hy.1)] at H
    exact (le_abs_self _).trans H
  have hEd := clamped_edge_integrable Q lo r L hlo hr (mixedExposure_ac S x a b δ hx hδ hg)
    hSupp p hp hEdgeBound
  have hF : 0 < F := (SAQG.Release.MixedInverse.physical_mixed_pair_released S M x a b δ
    hM hx ha hb hδ hg).1
  have hMass : Q.mu ≠ 0 := by
    intro he
    unfold F SAQG.Release.MixedInverse.physicalInertia at hF
    simp [he,Measure.real_def] at hF
  let K0 := -lo*(M/(32*Real.pi^2))*(∫ y : ℝ, y/(y-lo) ∂Q.mu)
  have hK0 : K0 < -F*lo := literal_edge_strict_massless Q M lo hM hlo hMass hSupp hEd
  have hJ : EventuallyEq (𝓝[>] (0:ℝ)) (fun h => pairLipValue p M (lo+h) r)
      (fun h => fixedLip p M lo (lo+h)) := by
    have H : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h ∈ Ioo (0:ℝ) r := Ioo_mem_nhdsGT hr
    filter_upwards [H] with h hh
    have ht : |(lo+h)-lo| < r := by rw [show (lo+h)-lo=h by ring,abs_of_pos hh.1]; exact hh.2
    have hs : 4*lowest S x < lo+h := by change lo<lo+h; linarith [hh.1]
    exact tendsto_nhds_unique (hAt _ ht)
      (actual_fixed_lip S M x a b δ _ hM hx ha hb hδ hg hv hd hs).1
  have hEqK : K1 = K0 := by
    have hV := literal_edge_trace Q M lo hlo hSupp hEd
    have H := tendsto_nhds_unique (hAt lo (by simpa only [sub_self,abs_zero] using hr)) hV
    -- The edge lip is continuous up to the actual fixed radius. To
    -- compare its real end value, use the same moving PV definition.
    have hwM : Measurable w := measurable_id.mul hpM
    have hwT := weightedSpectralDensity_integrable_tail Q p hp
    have hPV := SAQG.Release.MovingPrincipalValue.principalValue_continuousAt w lo r hr hwM L hL hwT
    have hC1 : ContinuousAt (fun s : ℝ => (SAQG.Release.PrincipalValue.principalValue w s r:ℂ)) lo :=
      Complex.continuous_ofReal.continuousAt.comp hPV
    have hC2 : ContinuousAt (fun s : ℝ => (↑(Real.pi*w s):ℂ)*Complex.I) lo :=
      (Complex.continuous_ofReal.continuousAt.comp (hwn.const_mul Real.pi)).mul_const Complex.I
    have hC3 : ContinuousAt (fun s : ℝ => (-(s:ℂ))*((M/(32*Real.pi^2):ℝ):ℂ)) lo := by fun_prop
    have hC : ContinuousAt (fun s : ℝ => pairLipValue p M s r) lo := hC3.mul (hC1.add hC2)
    have hK := tendsto_nhds_unique hMoving (hC.tendsto.comp hs0)
    exact Complex.ofReal_injective (hK.trans H)
  exact ⟨K0,hK0, hEqK ▸ hMoving.congr' hJ⟩

#print axioms literal_edge_trace
#print axioms literal_edge_strict_massless
#print axioms actual_fixed_edge_below_massless
end
end SAQG.Release.RecordBandEdge
