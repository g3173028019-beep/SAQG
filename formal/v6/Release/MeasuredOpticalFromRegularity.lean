import Release.AllBandPhysicalDensity
import Release.MeasuredContinuumPositive
import Release.ReleasedOpenBand
import Release.ReleasedMeasureUnique

/-! The optical inversion adapter for the actual continuous clamped
finite-port spectrum, under a visible physical weighted regularity
hypothesis. The actual Abel proof discharges that hypothesis separately. -/
namespace SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredAllTimelike SAQG.Release.MeasuredTimelike
open SAQG.Release.MeasuredContinuumPositive
open SAQG.Release.ReleasedOpenBand SAQG.Release.ReleasedMeasureUnique
open SAQG.Release.ReleasedAnalyticIdentity
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def clampedRepresentative (S : SpectralPort ι) (x a b s : ℝ) : ℝ :=
  (actualClampedDensityENNReal S x a b s).toReal

/-- Local finiteness and Lipschitz of the actual weighted clamped
representative, not of a free choice of version or released RR density. -/
def PhysicalWeightedRegular (S : SpectralPort ι) (x a b : ℝ) : Prop :=
  ∀ l r : ℝ, 0 < l →
    (∀ s ∈ Icc l r, actualClampedDensityENNReal S x a b s < ∞) ∧
    ∃ C : ℝ≥0, LipschitzOnWith C
      (weightedSpectralDensity (clampedRepresentative S x a b)) (Icc l r)

private theorem threshold_positive (S : SpectralPort ι) (x : ℝ) (hx : 0 ≤ x) :
    0 < 4*lowest S x := by
  rw [lowest_eq S x hx]
  positivity [(loadedPort S x hx).positive (firstIndex S x hx)]

theorem all_physical_optical_bands (S : SpectralPort ι) (x a b hi : ℝ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (hReg : PhysicalWeightedRegular S x a b)
    (hhi : 4*lowest S x < hi) :
    OpenBand (clampedRepresentative S x a b) (4*lowest S x) hi := by
  have hEdge := threshold_positive S x hx
  refine ⟨hEdge,hhi,?_,?_⟩
  · intro s hs
    have hF := (hReg s s (hEdge.trans hs.1)).1
      s ⟨le_rfl,le_rfl⟩
    exact ENNReal.toReal_pos
      (actual_clamped_density_pos_above S x a b s hx ha hb hv hd hs.1).ne' hF.ne
  · intro l r hl _ _
    exact (hReg l r (hEdge.trans hl)).2

/-- Every strict above-edge energy has a real principal value and the
actual absorptive imaginary partner, including finite higher openings. -/
theorem actual_full_lower_lip (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (hReg : PhysicalWeightedRegular S x a b)
    (hs : 4*lowest S x < s) :
    let p := clampedRepresentative S x a b
    let r := (s-4*lowest S x)/2
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    Tendsto (fun ε : ℝ => pairResponseComplex Q M (Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ)) (𝓝 (pairLipValue p M s r)) ∧
      pairLipValue p M s r ≠ 0 := by
  intro p r Q
  have hr : 0 < r := half_pos (sub_pos.mpr hs)
  have h₀ : 0 < s-r := by
    unfold r
    linarith [threshold_positive S x hx]
  obtain ⟨L,hL⟩ := (hReg (s-r) (s+r) h₀).2
  have hQ : ∀ y, |y-s| < r →
      |weightedSpectralDensity p y-weightedSpectralDensity p s| ≤ (L:ℝ)*|y-s| := by
    intro y hy
    have h := abs_lt.mp hy
    have hy' : y ∈ Icc (s-r) (s+r) := ⟨by linarith [h.1],by linarith [h.2]⟩
    have hs' : s ∈ Icc (s-r) (s+r) := ⟨by linarith,by linarith⟩
    simpa only [weightedSpectralDensity,clampedRepresentative,p,Real.dist_eq] using hL.dist_le_mul y hy' s hs'
  have hpm : Measurable p := (actualClampedDensity_measurable S x a b).ennreal_toReal
  have hp := actual_mixed_density_representative S x a b δ hx hδ hg
  refine ⟨mixedPair_full_lowerLip S M x a b δ s r L hx hδ hg p hpm hp hr L.coe_nonneg hQ,?_⟩
  apply pairLip_nonzero p M s r hM ((threshold_positive S x hx).trans hs)
  exact (all_physical_optical_bands S x a b (s+1) hx ha hb hv hd hReg (by linarith)).positive
    s ⟨hs,by linarith⟩

/-- The exact optical density formula on any finite above-threshold band
for the one actual N, not a newly fitted measure for each interval. -/
theorem actual_released_optical_on_band (S : SpectralPort ι) (M x a b δ hi : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (hReg : PhysicalWeightedRegular S x a b)
    (hhi : 4*lowest S x < hi) (N : Measure ℝ)
    (hN : RetardedPresentation (mixedExposureShearMeasure S x a b δ hx hδ hg) M
      (MixedInverse.physicalInertia (mixedExposureShearMeasure S x a b δ hx hδ hg) M) N) :
    let p := clampedRepresentative S x a b
    let s₀ := 4*lowest S x
    (∀ s ∈ Ioo s₀ hi, N {s} = 0) ∧
      N.restrict (Ioo s₀ hi) = (volume.restrict (Ioo s₀ hi)).withDensity
        (fun s => ENNReal.ofReal (bandDensity p M s₀ hi s)) := by
  intro p s₀
  let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
  let F := MixedInverse.physicalInertia Q M
  have hpm : Measurable p := (actualClampedDensity_measurable S x a b).ennreal_toReal
  have hp := actual_mixed_density_representative S x a b δ hx hδ hg
  obtain ⟨J,hJgap,hJC,hJa,hJE⟩ := physical_open_band_measure S M x a b δ s₀ hi hM hx ha hb hδ hg
    p hpm hp (all_physical_optical_bands S x a b hi hx ha hb hv hd hReg hhi)
  have hJ : RetardedPresentation Q M F J :=
    ⟨hJgap.mono fun _ h => (by positivity : 0 ≤ 4*δ).trans h,hJC⟩
  rw [retarded_presentation_unique Q M F N J hN hJ]
  exact ⟨hJa,hJE⟩

/-- The optical representative on a genuine above-edge band is
strictly positive at every point. This does not assert pointwise
positivity of an arbitrary a.e.-equivalent RN representative. -/
theorem actual_optical_rep_pos (S : SpectralPort ι) (M x a b hi s : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (hReg : PhysicalWeightedRegular S x a b)
    (hs : s ∈ Ioo (4*lowest S x) hi) :
    0 < bandDensity (clampedRepresentative S x a b) M (4*lowest S x) hi s := by
  let p := clampedRepresentative S x a b
  have hsPos := (threshold_positive S x hx).trans hs.1
  have hp := (all_physical_optical_bands S x a b hi hx ha hb hv hd hReg (hs.1.trans hs.2)).positive s hs
  have hK := Complex.normSq_pos.mpr
    (pairLip_nonzero p M s (bandRadius (4*lowest S x) hi s) hM hsPos hp)
  unfold bandDensity clampedPairAbsorption
  exact div_pos (by positivity [hp,hsPos]) (mul_pos (by positivity) hK)

#print axioms all_physical_optical_bands
#print axioms actual_full_lower_lip
#print axioms actual_released_optical_on_band
#print axioms actual_optical_rep_pos

end
end SAQG.Release.MeasuredOpticalFromRegularity
