import Release.AllBandRegularity
import Release.MeasuredContinuumPositive
import Release.MeasuredOpticalFromRegularity
import Release.ReleasedMeasureUnique

/-! Whole positive-load continuous cut for the physical finite-port
model: genuine complex lower lip and density of the same released N.
The only spectral assumptions are those of the measured model. -/
namespace SAQG.Release.MeasuredFullOptical
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredAllTimelike SAQG.Release.MeasuredTimelike
open SAQG.Release.MeasuredContinuumPositive SAQG.Release.AllBandRegularity
open SAQG.Release.ReleasedOpenBand SAQG.Release.ReleasedMeasureUnique
open SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.MeasuredOpticalFromRegularity
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual finite measured spectrum discharges the weighted regularity
interface for every compact positive probe interval. This is the physical
Abel theorem, not an assumption of a branch-cut boundary value. -/
theorem actual_measured_weighted_regular (S : SpectralPort ι) (x a b : ℝ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S)) :
    PhysicalWeightedRegular S x a b := by
  intro l r hl
  exact actual_weighted_lipschitz S hv hd x a b l r hx ha hb hl

variable [Nonempty ι]

theorem all_physical_optical_bands (S : SpectralPort ι) (x a b hi : ℝ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (hhi : 4*lowest S x < hi) :
    OpenBand (clampedRepresentative S x a b) (4*lowest S x) hi := by
  exact MeasuredOpticalFromRegularity.all_physical_optical_bands
    S x a b hi hx ha hb hv hd (actual_measured_weighted_regular S x a b hx ha hb hv hd) hhi

theorem actual_full_lower_lip (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (hs : 4*lowest S x < s) :
    let p := clampedRepresentative S x a b
    let r := (s-4*lowest S x)/2
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    Tendsto (fun ε : ℝ => pairResponseComplex Q M (Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ)) (𝓝 (pairLipValue p M s r)) ∧
      pairLipValue p M s r ≠ 0 := by
  exact MeasuredOpticalFromRegularity.actual_full_lower_lip
    S M x a b δ s hM hx ha hb hδ hg hv hd
    (actual_measured_weighted_regular S x a b hx ha hb hv hd) hs

theorem actual_released_optical_on_band (S : SpectralPort ι) (M x a b δ hi : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (hhi : 4*lowest S x < hi) (N : Measure ℝ)
    (hN : RetardedPresentation (mixedExposureShearMeasure S x a b δ hx hδ hg) M
      (MixedInverse.physicalInertia (mixedExposureShearMeasure S x a b δ hx hδ hg) M) N) :
    let p := clampedRepresentative S x a b
    let s₀ := 4*lowest S x
    (∀ s ∈ Ioo s₀ hi, N {s} = 0) ∧
      N.restrict (Ioo s₀ hi) = (volume.restrict (Ioo s₀ hi)).withDensity
        (fun s => ENNReal.ofReal (bandDensity p M s₀ hi s)) := by
  exact MeasuredOpticalFromRegularity.actual_released_optical_on_band
    S M x a b δ hi hM hx ha hb hδ hg hv hd
    (actual_measured_weighted_regular S x a b hx ha hb hv hd) hhi N hN

theorem actual_optical_rep_pos (S : SpectralPort ι) (M x a b hi s : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (hs : s ∈ Ioo (4*lowest S x) hi) :
    0 < bandDensity (clampedRepresentative S x a b) M (4*lowest S x) hi s := by
  exact MeasuredOpticalFromRegularity.actual_optical_rep_pos
    S M x a b hi s hM hx ha hb hv hd
    (actual_measured_weighted_regular S x a b hx ha hb hv hd) hs

#print axioms actual_measured_weighted_regular
#print axioms all_physical_optical_bands
#print axioms actual_full_lower_lip
#print axioms actual_released_optical_on_band
#print axioms actual_optical_rep_pos

end
end SAQG.Release.MeasuredFullOptical
