import Release.HalfLineOpticalEnds
import Release.ActualReleasedSupport
import Release.ActualInverseVariance

/-! One §33 certificate for the literal actual released spectrum:
positive retarded inverse, its global optical formula for one chosen
cut representative, support, inverse moments and both endpoint laws. -/
namespace SAQG.Release.PhysicalOpticalCertificate
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.HalfLineOpticalEnds
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.MeasuredFirstOpening
open SAQG.Release.MeasuredAllTimelike SAQG.Release.MeasuredTimelike SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ReleasedBelowFirstThreshold
open SAQG.Release.ActualReleasedSupport SAQG.Release.ActualInverseMoments
open SAQG.Release.ActualInverseVariance SAQG.Release.InverseMoments
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1350000

/-- The physical certificate refers to one measure and one pair of
boundary functions, not just separate local RN versions. -/
structure Certificate (Q : PositiveShearMeasure) (M lo m tailScale : ℝ) (p : ℝ → ℝ)
    (N : Measure ℝ) : Prop where
  inertiaPos : 0 < MixedInverse.physicalInertia Q M
  retarded : RetardedPresentation Q M (MixedInverse.physicalInertia Q M) N
  chosenMeasurable : Measurable (halfDensity p M lo)
  exactMeasure : N = volume.withDensity (fun s => ENNReal.ofReal (halfDensity p M lo s))
  exactSupport : N.support = Ici lo
  atomFree : ∀ s : ℝ, N {s} = 0
  pointwiseCut : ∀ s > lo,
    Tendsto (fun ε : ℝ => clampedComplex Q M (Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ)) (𝓝 (fixedLip p M lo s)) ∧
    fixedLip p M lo s ≠ 0 ∧ 0 < halfDensity p M lo s ∧
    halfDensity p M lo s =
      clampedPairAbsorption p M s/(2*Real.pi*Complex.normSq (fixedLip p M lo s))
  firstInverseMoment : Integrable (kernel 0 0) N ∧
    moment N 0 0 = moment (normalizedActualClamped Q) 0 0/MixedInverse.physicalInertia Q M
  secondInverseMoment : Integrable (kernel 1 0) N ∧
    moment N 1 0 =
      (moment (normalizedActualClamped Q) 1 0-(moment (normalizedActualClamped Q) 0 0)^2)/
        MixedInverse.physicalInertia Q M
  inverseVarianceStrict :
    0 < moment (normalizedActualClamped Q) 1 0-(moment (normalizedActualClamped Q) 0 0)^2
  lowerEdge : ∃ Ks : ℝ, Ks < 0 ∧
    Tendsto (fun h : ℝ => fixedLip p M lo (lo+h)) (𝓝[>] (0:ℝ)) (𝓝 (Ks:ℂ)) ∧
    Tendsto (fun h : ℝ => halfDensity p M lo (lo+h)/(h*Real.sqrt h))
      (𝓝[>] (0:ℝ)) (𝓝 (M*Real.sqrt lo/(192*Real.pi^2*Ks^2)))
  logarithmicHighLip :
    Tendsto (fun s => (fixedLip p M lo s).re/Real.log (s/m)) atTop (𝓝 (tailScale/(16*Real.pi^2)))
  densityHighTail :
    Tendsto (fun s => (Real.log (s/m))^2*halfDensity p M lo s) atTop (𝓝 (16*Real.pi^2/tailScale))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The unique physical finite-port released measure satisfies the
whole above-threshold optical law with one exact representative,
including the same endpoint and inverse-moment coefficients. Finite
matched ports, not interacting or nonlinear UV completions, are used. -/
theorem unique_full_physical_optical_certificate (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ m : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i)
    (hd : Function.Injective (baseGap S)) (hm : 0 < m) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    ∃! N : Measure ℝ, Certificate Q M lo m (M*a*b) p N := by
  intro Q p lo
  let F := MixedInverse.physicalInertia Q M
  let n := halfDensity p M lo
  obtain ⟨_,_,_,N,hGap,hResp,hFirstAtom⟩ :=
    actual_first_edge_observables S B M x a b δ hM hx ha hb hδ hg hv hd
  have hRet : RetardedPresentation Q M F N :=
    ⟨hGap.mono fun _ h => (by positivity : 0 ≤ 4*δ).trans h,hResp⟩
  have hF : 0 < F := (MixedInverse.physical_mixed_pair_released S M x a b δ
    hM hx ha hb hδ hg).1
  have hpM : Measurable p := (actualClampedDensity_measurable S x a b).ennreal_toReal
  have hR := actual_released_halfLine S M x a b δ hM hx ha hb hδ hg hv hd N hRet
  have hLedge : ∀ᵐ t ∂N, lo ≤ t :=
    actual_released_support_true_threshold S M x a b δ hM hx ha hb hδ hg N hRet
  have hNe : ∀ᵐ t ∂N, t ≠ lo := by simpa [ae_iff] using hFirstAtom
  have hIn : ∀ᵐ t ∂N, t ∈ Ioi lo := by
    filter_upwards [hLedge,hNe] with t ht hne
    exact lt_of_le_of_ne ht hne.symm
  have hFull : N = volume.withDensity (fun s => ENNReal.ofReal (n s)) := by
    calc
      N = N.restrict (Ioi lo) := (Measure.restrict_eq_self_of_ae_mem hIn).symm
      _ = (volume.restrict (Ioi lo)).withDensity (fun s => ENNReal.ofReal (n s)) := hR
      _ = _ := by
        rw [← withDensity_indicator measurableSet_Ioi]
        congr 1
        funext s
        by_cases hs : s ∈ Ioi lo
        · rw [indicator_of_mem hs]
        · rw [indicator_of_notMem hs]
          simp [n,halfDensity,show ¬ lo<s from hs]
  have hAC : N ≪ volume := by
    rw [hFull]
    exact withDensity_absolutelyContinuous volume _
  have hMom := inverse_moments_of_every_actual_retarded_presentation S M x a b δ
    hM hx ha hb hδ hg N hRet
  have hVar := actual_normalized_clamped_inverse_variance_strict S M x a b δ hM hx ha hb hδ hg hv hd
  have hEnd := halfLine_high_limits S M x a b δ m hM hx ha hb hδ hg hv hd hm
  refine ⟨N,⟨hF,hRet,halfDensity_measurable p hpM M lo,hFull,
    actual_released_support_eq S B M x a b δ hM hx ha hb hδ hg hv hd N hRet,
    fun s => hAC (by simp),?_,⟨hMom.1,hMom.2.1⟩,⟨hMom.2.2.1,hMom.2.2.2⟩,
    hVar,halfLine_first_edge S B M x a b δ hM hx ha hb hδ hg hv hd,hEnd.1,?_⟩,?_⟩
  · intro s hs
    obtain ⟨hT,hK⟩ := actual_fixed_lip S M x a b δ s hM hx ha hb hδ hg hv hd hs
    exact ⟨hT,hK,actual_halfDensity_pos S M x a b δ s hM hx ha hb hδ hg hv hd hs,
      halfDensity_physical_numerator p M lo s hs⟩
  · exact hEnd.2
  · intro J hJ
    exact retarded_presentation_unique Q M F J N hJ.retarded hRet

#print axioms unique_full_physical_optical_certificate
end
end SAQG.Release.PhysicalOpticalCertificate
