import Release.FiniteRecordBand
import Release.CoherentCrossingComparison

/-! §34 physical interface. The proposed record profile is integrated
against the same exact released spectrum. Any comparison to measured
coherent production is an independent visible premise, never obtained
from an isolated exchange or inferred from the scalar linear response. -/
namespace SAQG.Release.MeasuredCrossingBand
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.RecordBandOptics SAQG.Release.FiniteRecordBand
open SAQG.Release.Crossing SAQG.Release.Angular
open Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 1050000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A single positive below-finite-energy model band exists independently
of the copy count; its membership as a measured coherent subchannel,
the hard crossed data and the actual remainder must all still be supplied. -/
theorem actual_readout_conditional_finite_upper (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i)
    (hd : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    ∃ l u B₁ : ℝ, lo < l ∧ l < u ∧ 0 < B₁ ∧
      B₁ = unitBandWeight Q p lo (Ioo l u) ∧
      ∀ (d : HardData (volume : Measure ℝ)) (M Smax a₀ : ℝ), 0 < M →
        d.band = Ioo l u → d.r < Smax → u ≤ Smax →
        CoherentDominance d Q p M lo → d.Ar ≤ a₀/M → a₀/(3*B₁) ≤ Smax →
        (∫ s in Icc d.r Smax, spinFourDensity d.w s) ≥ 3*B₁/M-|d.remainder| := by
  intro Q p lo
  obtain ⟨l,u,hl,hlu,hI,hB⟩ := actual_unit_nonzero_band S B x a b δ hx ha hb hδ hg hv hd
  let B₁ := unitBandWeight Q p lo (Ioo l u)
  refine ⟨l,u,B₁,hl,hlu,hB,rfl,?_⟩
  intro d M Smax a₀ hM hbd hs _ hC hA hFixed
  have hI' : IntegrableOn (weightedProfile Q p 1 lo) d.band := by rwa [hbd]
  have hB' : 0 < unitBandWeight Q p lo d.band := by rw [hbd]; exact hB
  rw [show B₁=unitBandWeight Q p lo d.band by rw [hbd]] at hFixed ⊢
  exact fixed_upper_crossing_from_coherent_model d Q p M lo Smax a₀ hM hs hI' hB' hC hA hFixed

/-- The comparison energy can be selected before varying M or seeing
any hard data. The part that depends on experiment is explicitly the
coherent band dominance, hard-moment bound, and residual derivative. -/
theorem choose_copy_independent_crossing_window (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b δ a₀ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i)
    (hd : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    ∃ l u B₁ Smax : ℝ, lo < l ∧ l < u ∧ 0 < B₁ ∧
      B₁ = unitBandWeight Q p lo (Ioo l u) ∧ Smax = max u (a₀/(3*B₁)) ∧
      ∀ (d : HardData (volume : Measure ℝ)) (M : ℝ), 0 < M →
        d.band = Ioo l u → CoherentDominance d Q p M lo → d.Ar ≤ a₀/M →
        (∫ s in Icc d.r Smax, spinFourDensity d.w s) ≥ 3*B₁/M-|d.remainder| := by
  intro Q p lo
  obtain ⟨l,u,B₁,hl,hlu,hB,hBdef,H⟩ :=
    actual_readout_conditional_finite_upper S B x a b δ hx ha hb hδ hg hv hd
  let Smax := max u (a₀/(3*B₁))
  refine ⟨l,u,B₁,Smax,hl,hlu,hB,hBdef,rfl,?_⟩
  intro d M hM hBand hC hA
  let y := (l+u)/2
  have hy : y ∈ d.band := by
    rw [hBand]
    exact ⟨by unfold y; linarith,by unfold y; linarith⟩
  have hrY : d.r ≤ y := d.band_subset hy
  have hrU : d.r < u := hrY.trans_lt (by unfold y; linarith)
  have hU : u ≤ Smax := le_max_left _ _
  exact H d M Smax a₀ hM hBand (hrU.trans_le hU) hU hC hA (le_max_right _ _)

#print axioms actual_readout_conditional_finite_upper
#print axioms choose_copy_independent_crossing_window
end
end SAQG.Release.MeasuredCrossingBand
