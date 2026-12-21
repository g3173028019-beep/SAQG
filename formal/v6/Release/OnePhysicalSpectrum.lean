import Release.MeasuredFirstOpening
import Release.ReleasedMeasuredDensity
import Release.ReleasedDensityTail
import Release.ReleasedMeasureUnique

/-! End-to-end joint certificate: the actual response has one physically
calibrated positive inverse measure. The exact first open interval and
the exact high tail belong to that unique measure. There is no claim
that the unverified region between the intervals is empty or smooth. -/
namespace SAQG.Release.OnePhysicalSpectrum
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.MeasuredFirstBranch SAQG.Release.MeasuredFirstOpening
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open SAQG.Release.ReleasedMeasuredDensity SAQG.Release.ReleasedMeasureUnique
open SAQG.Release.ReleasedAnalyticIdentity SAQG.Release.FirstBandRelease SAQG.Release.ReleasedDensityTail
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1150000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem unique_actual_inverse_with_both_measured_bands (S : SpectralPort ι) (B : BaseFirstTwo S)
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
    let n := fun s => highClampedAbsorption S M x a b s/(2*Real.pi*Complex.normSq (K s))
    lo<hi ∧ Tendsto (fun s => (Real.log (s/m))^2*n s) atTop (𝓝 (16*Real.pi^2/(M*a*b))) ∧
    ∃! N : Measure ℝ, RetardedPresentation Q M F N ∧ (∀ᵐ y ∂N, 4*δ ≤ y) ∧ N {lo}=0 ∧
      (∀ s ∈ Ioo lo hi, N {s}=0) ∧
      N.restrict (Ioo lo hi) =
        (volume.restrict (Ioo lo hi)).withDensity (fun s => ENNReal.ofReal (SAQG.Release.ReleasedOpenBand.bandDensity p M lo hi s)) ∧
      N.restrict (Ioi (16*U)) =
        (volume.restrict (Ioi (16*U))).withDensity (fun s => ENNReal.ofReal (n s)) := by
  intro Q F lo hi R p U K n
  obtain ⟨Nil, hgap, hc, hAtoms, hlow⟩ :=
    actual_first_window_released S B M x a b δ hM hx ha hb hd hg hv hDist
  obtain ⟨hlh, _, _, Ne, hGapE, hcE, hEdge⟩ :=
    actual_first_edge_observables S B M x a b δ hM hx ha hb hd hg hv hDist
  obtain ⟨Nh,hGapH,hcH,hHigh⟩ := physical_released_high_measure S M x a b δ hM hx ha hb hd hg
  have hP (N : Measure ℝ) (hgapN : ∀ᵐ y ∂N, 4*δ≤y)
      (hEq : ∀ z ∈ SAQG.Release.ReleasedAnalyticIdentity.retardedDomain,
        Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
          (clampedComplex Q M z)⁻¹ = ((F:ℂ)*z)⁻¹+∫ y, ((y:ℂ)+z)⁻¹ ∂N) :
      RetardedPresentation Q M F N :=
    ⟨hgapN.mono (fun _ h => (by positivity : 0≤4*δ).trans h),hEq⟩
  have e₁ : Ne=Nil := retarded_presentation_unique Q M F Ne Nil
    (hP Ne hGapE hcE) (hP Nil hgap hc)
  have e₂ : Nh=Nil := retarded_presentation_unique Q M F Nh Nil
    (hP Nh hGapH hcH) (hP Nil hgap hc)
  rw [e₁] at hEdge
  rw [e₂] at hHigh
  refine ⟨hlh,physical_released_density_tail S M x a b δ m hM hx ha hb hd hg hm, ?_⟩
  refine ⟨Nil,⟨hP Nil hgap hc,hgap,hEdge,hAtoms,hlow,hHigh⟩, ?_⟩
  intro N hN
  exact retarded_presentation_unique Q M F N Nil hN.1 (hP Nil hgap hc)

#print axioms unique_actual_inverse_with_both_measured_bands
end
end SAQG.Release.OnePhysicalSpectrum
