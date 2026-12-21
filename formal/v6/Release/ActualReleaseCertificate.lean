import Release.ActualReleasedSupport
import Release.ActualInverseVariance

/-! Joint physical release certificate (rev:released, rev:inverse and the
actual endpoint laws). Every conclusion is on the one retarded measure of
the same preparation; independent existentials are identified before use. -/
namespace SAQG.Release.ActualReleaseCertificate
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open SAQG.Release.MeasuredFirstBranch SAQG.Release.ReleasedOpenBand
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ActualReleasedSpectrumDensity
open SAQG.Release.ActualReleasedSupport SAQG.Release.ActualInverseMoments
open SAQG.Release.ActualInverseVariance SAQG.Release.InverseMoments
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_joint_released_spectrum_certificate (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ m : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0<S.w i)
    (hDist : Function.Injective (baseGap S)) (hm : 0<m) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let I := moment P 0 0
    let J₂ := moment P 1 0
    let lo := 4*lowest S x
    let hi := min (4*lowest S (x+min a b))
      ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2)
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (FirstBandProfile.density R lo) (spectralDensity Q)
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    let K := fullLip Q (actualSamples S x a b) U M
    let n_hi := fun s => highClampedAbsorption S M x a b s/(2*Real.pi*Complex.normSq (K s))
    let n_lo := bandDensity p M lo hi
    lo<hi ∧ 0<J₂-I^2 ∧
    ∃! N : Measure ℝ, RetardedPresentation Q M F N ∧
      N.support = Ici lo ∧ N = volume.withDensity (N.rnDeriv volume) ∧
      (∀ s : ℝ, N {s}=0) ∧
      Integrable (kernel 0 0) N ∧ moment N 0 0=I/F ∧
      Integrable (kernel 1 0) N ∧ moment N 1 0=(J₂-I^2)/F ∧
      N.restrict (Ioo lo hi) =
        (volume.restrict (Ioo lo hi)).withDensity (fun s => ENNReal.ofReal (n_lo s)) ∧
      N.restrict (Ioi (16*U)) =
        (volume.restrict (Ioi (16*U))).withDensity (fun s => ENNReal.ofReal (n_hi s)) ∧
      Tendsto (fun s => (Real.log (s/m))^2*n_hi s) atTop (𝓝 (16*Real.pi^2/(M*a*b))) ∧
      ∃ Kstar : ℝ, Kstar<0 ∧ Tendsto (fun h : ℝ => n_lo (lo+h)/(h*Real.sqrt h))
        (𝓝[>] (0:ℝ)) (𝓝 (M*Real.sqrt lo/(192*Real.pi^2*Kstar^2))) := by
  intro Q F P I J₂ lo hi R p U K n_hi n_lo
  obtain ⟨hBand,⟨N,⟨hRet,_,hDensity,_,hNo,hLow,hHigh,hTail,Kstar,hK,hFirst⟩,_⟩⟩ :=
    unique_actual_released_spectrum_globally_has_density S B M x a b δ m hM hx ha hb hd hg hv hDist hm
  have hSupport : N.support = Ici lo :=
    actual_released_support_eq S B M x a b δ hM hx ha hb hd hg hv hDist N hRet
  obtain ⟨hM₀,hI,hM₁,hJ⟩ :=
    inverse_moments_of_every_actual_retarded_presentation S M x a b δ hM hx ha hb hd hg N hRet
  have hStrict : 0<J₂-I^2 :=
    actual_normalized_clamped_inverse_variance_strict S M x a b δ hM hx ha hb hd hg hv hDist
  refine ⟨hBand,hStrict,⟨N,⟨hRet,hSupport,hDensity,hNo,hM₀,hI,hM₁,hJ,hLow,hHigh,hTail,Kstar,hK,hFirst⟩,?_⟩⟩
  intro J hJ'
  exact retarded_presentation_unique Q M F J N hJ'.1 hRet

#print axioms actual_joint_released_spectrum_certificate
end
end SAQG.Release.ActualReleaseCertificate
