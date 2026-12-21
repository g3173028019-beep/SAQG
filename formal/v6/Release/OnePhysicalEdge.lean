import Release.OnePhysicalSpectrum
import Release.FirstReleasedEdgeCoefficient

/-! The opening and asymptotic laws refer to the same positive
released measure identified by the full actual inverse. -/
namespace SAQG.Release.OnePhysicalEdge
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.MeasuredFirstBranch SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open SAQG.Release.ReleasedAnalyticIdentity SAQG.Release.ReleasedMeasureUnique
open SAQG.Release.ReleasedOpenBand SAQG.Release.OnePhysicalSpectrum
open SAQG.Release.FirstReleasedEdgeCoefficient
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1150000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem unique_actual_released_spectrum_with_both_end_laws (S : SpectralPort ι) (B : BaseFirstTwo S)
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
    ∃! N : Measure ℝ, RetardedPresentation Q M F N ∧ (∀ᵐ y ∂N, 4*δ ≤ y) ∧ N {lo}=0 ∧
      (∀ s ∈ Ioo lo hi, N {s}=0) ∧
      N.restrict (Ioo lo hi) =
        (volume.restrict (Ioo lo hi)).withDensity (fun s => ENNReal.ofReal (n_lo s)) ∧
      N.restrict (Ioi (16*U)) =
        (volume.restrict (Ioi (16*U))).withDensity (fun s => ENNReal.ofReal (n_hi s)) ∧
      Tendsto (fun s => (Real.log (s/m))^2*n_hi s) atTop (𝓝 (16*Real.pi^2/(M*a*b))) ∧
      ∃ Kstar : ℝ, Kstar<0 ∧ Tendsto (fun h : ℝ => n_lo (lo+h)/(h*Real.sqrt h))
        (𝓝[>] (0:ℝ)) (𝓝 (M*Real.sqrt lo/(192*Real.pi^2*Kstar^2))) := by
  intro Q F lo hi R p U K n_hi n_lo
  obtain ⟨hBand,hTail,⟨N,⟨hC,hGap,hAtom,hNo,hL,hH⟩,_⟩⟩ :=
    unique_actual_inverse_with_both_measured_bands S B M x a b δ m hM hx ha hb hd hg hv hDist hm
  obtain ⟨J,hJ,hJC,hJL,Kstar,hKs,hFirst⟩ :=
    actual_first_released_density_edge S B M x a b δ hM hx ha hb hd hg hv hDist
  have hP : RetardedPresentation Q M F J :=
    ⟨hJ.mono (fun _ ht => (by positivity : 0≤4*δ).trans ht),hJC⟩
  have hSame : J=N := retarded_presentation_unique Q M F J N hP hC
  rw [hSame] at hJL
  refine ⟨hBand,⟨N, ⟨hC,hGap,hAtom,hNo,hJL,hH,hTail,Kstar,hKs,hFirst⟩,?_⟩⟩
  intro J hJ
  exact retarded_presentation_unique Q M F J N hJ.1 hC

#print axioms unique_actual_released_spectrum_with_both_end_laws
end
end SAQG.Release.OnePhysicalEdge
