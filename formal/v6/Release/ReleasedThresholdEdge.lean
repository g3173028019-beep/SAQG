import Release.ReleasedMeasuredDensity
import Dynamics.MixedPairBoundary

/-! Finite negative actual clamped boundary at the lowest threshold
when the edge-weighted Bochner integral is finite. Its reciprocal
cannot carry an atom there. This does not decide spectra in later gaps. -/
namespace SAQG.Release.ReleasedThresholdEdge
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.MeasuredTimelike SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.ReleasedIntervalInversion
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 800000

/-- A genuine first-edge (O(t-s)) bound for the weighted clamped
density suffices for absolute integrability of the edge transform. -/
theorem clamped_edge_integrable (P : PositiveShearMeasure)
    (s r C : ℝ) (hs : 0 < s) (hr : 0 < r)
    (hP : P.mu ≪ (volume : Measure ℝ)) (hSupport : ∀ᵐ y ∂P.mu, s < y)
    (p : ℝ → ℝ) (hp : p =ᵐ[volume] spectralDensity P)
    (hEdge : ∀ᵐ y ∂volume.restrict (Ioo s (s+r)), y*p y ≤ C*(y-s)) :
    Integrable (fun y : ℝ => y/(y-s)) P.mu := by
  let f : ℝ → ℝ := fun y => y/(y-s)
  let J := Ioo s (s+r)
  have hPfin := P.finite
  have hmeas : Measurable f := by unfold f; fun_prop
  have hgA : ∀ᵐ y ∂volume.restrict J, 0 ≤ p y :=
    ae_restrict_of_ae (hp.mono fun _ hy => hy.symm ▸ ENNReal.toReal_nonneg)
  have hgI : IntegrableOn (fun y : ℝ => p y*f y) J := by
    have hgMeas : AEMeasurable p volume := (spectralDensity_measurable P).aemeasurable.congr hp.symm
    have hp' : AEMeasurable p (volume.restrict J) :=
      hgMeas.mono_measure Measure.restrict_le_self
    have hC' : Integrable (fun _ : ℝ => C) (volume.restrict J) :=
      integrableOn_const (by simp [J])
    apply hC'.mono' (hp'.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
    filter_upwards [hgA,hEdge,ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with y hyp hy hyJ
    have hys : 0 < y-s := sub_pos.mpr hyJ.1
    have hy₀ : 0 < y := hs.trans hyJ.1
    rw [Real.norm_eq_abs]
    change |p y*(y/(y-s))| ≤ C
    rw [abs_of_nonneg (mul_nonneg hyp (div_nonneg hy₀.le hys.le))]
    rw [← mul_div_assoc,div_le_iff₀ hys,mul_comm (p y) y]
    exact hy
  have hSmall : Integrable (J.indicator f) P.mu := by
    apply (integrable_rnDeriv_smul_iff hP).1
    apply (hgI.integrable_indicator measurableSet_Ioo).congr
    filter_upwards [hp] with y hy
    rw [Set.indicator_mul_right]
    change p y*J.indicator f y = spectralDensity P y • J.indicator f y
    rw [hy,smul_eq_mul]
  have hFar : Integrable (Jᶜ.indicator f) P.mu := by
    refine Integrable.of_bound (hmeas.indicator measurableSet_Ioo.compl).aestronglyMeasurable
      (1+s/r) ?_
    filter_upwards [hSupport] with y hy
    by_cases hyJ : y ∈ J
    · have hh : y ∉ Jᶜ := by simpa using hyJ
      rw [Set.indicator_of_notMem hh,norm_zero]
      positivity
    · have hy' : s+r ≤ y := by
        by_contra! hx
        exact hyJ ⟨hy,hx⟩
      have hD : r ≤ y-s := by linarith
      have hyS : 0 < y-s := sub_pos.mpr hy
      have hy₀ : 0 < y := hs.trans hy
      rw [Set.indicator_of_mem (show y ∈ Jᶜ from hyJ),Real.norm_eq_abs]
      change |y/(y-s)| ≤ _
      rw [abs_of_nonneg (div_nonneg hy₀.le hyS.le)]
      calc
        _ = 1+s/(y-s) := by field_simp [hyS.ne']; ring
        _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left hs.le hr hD)
  exact (hSmall.add hFar).congr (ae_of_all _ fun y => by
    change J.indicator f y+Jᶜ.indicator f y = f y
    by_cases hy : y ∈ J <;> simp [hy])

/-- The actual response at a support edge has a finite strictly
negative lower-lip value, without a prescribed (K_*). -/
theorem clamped_edge_negative (P : PositiveShearMeasure) (M s : ℝ)
    (hM : 0 < M) (hs : 0 < s) (hMass : P.mu ≠ 0) (hSupport : ∀ᵐ y ∂P.mu, s < y)
    (hEdge : Integrable (fun y : ℝ => y/(y-s)) P.mu) :
    ∃ Kstar : ℝ, Kstar < 0 ∧
      Tendsto (fun ε : ℝ => clampedComplex P M (Boundary.denominator s ε 0))
        (𝓝[>] (0:ℝ)) (𝓝 (Kstar:ℂ)) := by
  let f := fun y : ℝ => y/(y-s)
  have hfpos : ∀ᵐ y ∂P.mu, 0 < f y := hSupport.mono fun y hy =>
    div_pos (hs.trans hy) (sub_pos.mpr hy)
  have hS : Function.support f =ᵐ[P.mu] univ := by
    filter_upwards [hfpos] with t ht
    simp [Function.mem_support,ht.ne']
  have hPos : 0 < ∫ y : ℝ, f y ∂P.mu :=
    (integral_pos_iff_support_of_nonneg_ae (hfpos.mono (fun _ h => h.le)) hEdge).2
      (by rw [measure_congr hS]; exact Measure.measure_univ_pos.2 hMass)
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
  let Kstar := -s*c*(∫ y : ℝ, f y ∂P.mu)
  refine ⟨Kstar,?_,?_⟩
  · unfold Kstar c
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (by positivity)) hPos
  · have ht := (hD.const_mul (c:ℂ)).mul hDom
    rw [integral_complex_ofReal] at ht
    have hEq : (c:ℂ)*(-(s:ℂ))*(↑(∫ y : ℝ, f y ∂P.mu):ℂ) = (Kstar:ℂ) := by
      unfold Kstar; push_cast; ring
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


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For the same positive released spectrum, a finite nonzero clamped
edge value excludes an atom at that edge. No density in a neighborhood
of the edge is used. -/
theorem measured_threshold_no_atom (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hs : 0 < s) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia Q M
    (∀ᵐ y ∂Q.mu, s < y) → Integrable (fun y : ℝ => y/(y-s)) Q.mu →
    ∃ N : Measure ℝ, (∀ᵐ y ∂N, 4*δ ≤ y) ∧
      (∀ z ∈ retardedDomain, Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
        (clampedComplex Q M z)⁻¹ = ((F:ℂ)*z)⁻¹+∫ y, ((y:ℂ)+z)⁻¹ ∂N) ∧
      N {s} = 0 := by
  intro Q F hSupp hEdge
  obtain ⟨N,hgap,hTail,hC⟩ := released_actual_retarded S M x a b δ hM hx ha hb hd hg
  have hiN := hTail 1 zero_lt_one
  have hN : ∀ᵐ y ∂N, 0 ≤ y := hgap.mono fun _ h => (by positivity : 0 ≤ 4*δ).trans h
  have hF : 0 < F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg).1
  have hQ0 : Q.mu ≠ 0 := by
    intro hz
    unfold F MixedInverse.physicalInertia at hF
    simp [hz,Measure.real] at hF
  obtain ⟨Ks,hKs,hLim⟩ := clamped_edge_negative Q M s hM hs hQ0 hSupp hEdge
  have hKs' : (Ks:ℂ) ≠ 0 := by exact_mod_cast hKs.ne
  have hi := Complex.continuous_im.continuousAt.tendsto.comp (hLim.inv₀ hKs')
  exact ⟨N,hgap,hC,no_atom_of_lip_tendsto Q M F N hF hN hiN hC s _ hi⟩
/-- Absolute continuity of the true clamped measure removes its own
endpoint atom.  A true lower support edge and an (O(y-s)) bound of the
measured weighted density then remove the *released* atom as well. -/
theorem actual_lowest_edge_no_atom (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hs : 0 < s) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia Q M
    (∀ᵐ y ∂Q.mu, s ≤ y) →
    (∃ r > 0, ∃ C : ℝ, ∀ᵐ y ∂volume.restrict (Ioo s (s+r)),
        y*spectralDensity Q y ≤ C*(y-s)) →
    ∃ N : Measure ℝ, (∀ᵐ y ∂N, 4*δ ≤ y) ∧
      (∀ z ∈ retardedDomain, Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
        (clampedComplex Q M z)⁻¹ = ((F:ℂ)*z)⁻¹+∫ y, ((y:ℂ)+z)⁻¹ ∂N) ∧
      N {s} = 0 := by
  intro Q F hSupp hEdge
  obtain ⟨r,hr,C,hC⟩ := hEdge
  have hAc := mixedExposure_ac S x a b δ hx hd hg
  have hN : Q.mu {s} = 0 := hAc (measure_singleton s)
  have hNe : ∀ᵐ y ∂Q.mu, y ≠ s := by simpa [ae_iff] using hN
  have hSupp' : ∀ᵐ y ∂Q.mu, s < y := hSupp.and hNe |>.mono fun _ h =>
    h.1.lt_of_ne h.2.symm
  have hI := clamped_edge_integrable Q s r C hs hr hAc hSupp' (spectralDensity Q) Filter.EventuallyEq.rfl hC
  exact measured_threshold_no_atom S M x a b δ s hM hx ha hb hd hg hs hSupp' hI

#print axioms actual_lowest_edge_no_atom
#print axioms measured_threshold_no_atom

#print axioms clamped_edge_integrable
#print axioms clamped_edge_negative

end
end SAQG.Release.ReleasedThresholdEdge
