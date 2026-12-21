import Release.ActualContinuumAbsoluteContinuity
import Release.ReleasedBelowFirstThreshold

/-! One actual positive released spectrum is an absolutely continuous
measure supported in the true continuum, not only smooth in two tested
windows. The checked lower and upper density laws are its restrictions. -/
namespace SAQG.Release.ActualReleasedSpectrumDensity
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open SAQG.Release.MeasuredFirstBranch SAQG.Release.ReleasedOpenBand
open SAQG.Release.ReleasedAnalyticIdentity SAQG.Release.ReleasedIntervalInversion
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ReleasedBelowFirstThreshold
open SAQG.Release.ActualContinuumAbsoluteContinuity SAQG.Release.OnePhysicalEdge
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem unique_actual_released_spectrum_globally_has_density (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ m : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0<S.w i)
    (hDist : Function.Injective (baseGap S)) (hm : 0<m) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia Q M
    let lo := 4*lowest S x
    let hi := min (4*lowest S (x+min a b))
      ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2)
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (FirstBandProfile.density R lo) (spectralDensity Q)
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    let K := fullLip Q (actualSamples S x a b) U M
    let n_hi := fun s => highClampedAbsorption S M x a b s/(2*Real.pi*Complex.normSq (K s))
    let n_lo := bandDensity p M lo hi
    lo<hi ∧
    ∃! N : Measure ℝ, RetardedPresentation Q M F N ∧ N ≪ volume ∧
      N = volume.withDensity (N.rnDeriv volume) ∧ N.restrict (Ioi lo) = N ∧
      (∀ s : ℝ, N {s}=0) ∧
      N.restrict (Ioo lo hi) =
        (volume.restrict (Ioo lo hi)).withDensity (fun s => ENNReal.ofReal (n_lo s)) ∧
      N.restrict (Ioi (16*U)) =
        (volume.restrict (Ioi (16*U))).withDensity (fun s => ENNReal.ofReal (n_hi s)) ∧
      Tendsto (fun s => (Real.log (s/m))^2*n_hi s) atTop (𝓝 (16*Real.pi^2/(M*a*b))) ∧
      ∃ Kstar : ℝ, Kstar<0 ∧ Tendsto (fun h : ℝ => n_lo (lo+h)/(h*Real.sqrt h))
        (𝓝[>] (0:ℝ)) (𝓝 (M*Real.sqrt lo/(192*Real.pi^2*Kstar^2))) := by
  intro Q F lo hi R p U K n_hi n_lo
  obtain ⟨hBand,⟨N,⟨hC,_,hAtom,_,hL,hH,hTail,Kstar,hKs,hFirst⟩,_⟩⟩ :=
    unique_actual_released_spectrum_with_both_end_laws S B M x a b δ m hM hx ha hb hd hg hv hDist hm
  obtain ⟨J,⟨hJC,_,_,hAC,_⟩,_⟩ :=
    actual_positive_released_continuum_ac S B M x a b δ hM hx ha hb hd hg hv hDist
  have hJN := retarded_presentation_unique Q M F J N hJC hC
  rw [hJN] at hAC
  have hLedge : ∀ᵐ t ∂N, lo≤t :=
    actual_released_support_true_threshold S M x a b δ hM hx ha hb hd hg N hC
  have hNe : ∀ᵐ t ∂N, t≠lo := by simpa [ae_iff] using hAtom
  have hSupp : ∀ᵐ t ∂N, t∈Ioi lo := by
    filter_upwards [hLedge,hNe] with t ht hne
    exact lt_of_le_of_ne ht hne.symm
  have hR := Measure.restrict_eq_self_of_ae_mem hSupp
  rw [hR] at hAC
  have hW : Integrable (fun y : ℝ => (y+1)⁻¹) N := by
    have hh := (hC.2 1 (Or.inl (show 0 < (1:ℂ).re by norm_num))).1
    apply (Complex.reCLM.integrable_comp hh).congr
    exact ae_of_all _ fun t => by simp [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_inv]
  haveI : IsLocallyFiniteMeasure N := weightedTail_locallyFinite N hC.1 hW
  have hD := Measure.withDensity_rnDeriv_eq N volume hAC
  have hNone (s : ℝ) : N {s}=0 := hAC (by simp)
  refine ⟨hBand,⟨N,⟨hC,hAC,hD.symm,hR,hNone,hL,hH,hTail,Kstar,hKs,hFirst⟩,?_⟩⟩
  intro J hJ
  exact retarded_presentation_unique Q M F J N hJ.1 hC

#print axioms unique_actual_released_spectrum_globally_has_density
end
end SAQG.Release.ActualReleasedSpectrumDensity
