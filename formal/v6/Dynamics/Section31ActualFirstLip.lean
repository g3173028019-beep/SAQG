import Dynamics.Section31ActualFirstWindow
import Release.MeasuredFullOptical
import Release.FirstBandProfile
import Release.FirstBandRelease
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Original §31: the actual all-energy clamped lower lip has the literal
positive Abel density at every point of the first comparison window.
The a.e. first-band identity is promoted only by proved continuity of
both physical weighted representatives on that window. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Release SAQG.Release.MeasuredFirstBranch
open SAQG.Release.FirstBandContactMeasure SAQG.Release.FirstBandRelease
open SAQG.Release.MeasuredAllTimelike SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1450000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem compact_lipschitz_covers_open_interval (f : ℝ→ℝ) (lo hi : ℝ)
    (H : ∀ l r : ℝ, lo<l → r<hi → ∃ C : ℝ≥0,LipschitzOnWith C f (Icc l r)) :
    ContinuousOn f (Ioo lo hi) := by
  intro s S
  let l := (lo+s)/2
  let r := (s+hi)/2
  have A : lo<l := by unfold l; linarith [S.1]
  have B : r<hi := by unfold r; linarith [S.2]
  have C : l<s := by unfold l; linarith [S.1]
  have D : s<r := by unfold r; linarith [S.2]
  obtain ⟨K,hK⟩ := H l r A B
  have G := (hK.continuousOn s ⟨C.le,D.le⟩).continuousAt (Icc_mem_nhds C D)
  exact G.continuousWithinAt

/-- Actual time-cut profile, at a literal fixed invariant, for the same
measured clamped port used in the first-window phase and readout. -/
theorem actual_pair_first_window_lip_profile
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M x a b δ s : ℝ)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B₀ : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i)
    (hDist : Function.Injective (baseGap S))
    (W : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X)) :
    let P := mixedExposureShearMeasure S x a b δ X D G
    let lo := 4*lowest S x
    let K := pairLipValue (clampedRepresentative S x a b) M s ((s-lo)/2)
    Tendsto (fun ε : ℝ=>pairResponseComplex P M (Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ)) (𝓝 K) ∧
    (-2)*K.im=Threshold.firstWindowCut (firstPairRatio S B x) lo M (s-lo) := by
  intro P lo K
  let j₂ := secondIndex S B x X
  let hi := min (4*lowest S (x+min a b))
    ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x X).mass j₂))^2)
  let R := firstPairRatio S B x
  let p := clampedRepresentative S x a b
  have hLo : 0<lo := by
    unfold lo
    rw [lowest_eq S x X]
    positivity [(loadedPort S x X).positive (firstIndex S x X)]
  have W' : s∈Ioo lo hi := ⟨W.1,W.2.trans_le (min_le_left _ _)⟩
  have hS : 0<s := hLo.trans W'.1
  have U : hi≤4*lowest S (x+min a b) := min_le_left _ _
  have U' : (hi-lo)/4≤lowest S (x+min a b)-lowest S x := by unfold lo; linarith
  obtain ⟨hRm,_,⟨C,hC⟩,_⟩ := lowest_ratio_regular S B x (min a b) X (lt_min A B₀) hv hDist
  have hLip : LipschitzOnWith C R (Icc (0:ℝ) ((hi-lo)/4)) :=
    hC.mono (Icc_subset_Icc_right U')
  have hCut : MeasuredElevenCut P (lowest S) (chartWeight S B) (inverseGap (lowest S) x a b)
      M x lo hi :=
    clamped_eleven_from_actual_matrix S B M x a b δ X A B₀ D G hv hDist j₂
      (secondIndex_spec S B x X).2
  have hRat (h : ℝ) (H : h∈Ioo (0:ℝ) ((hi-lo)/4)) :
      Threshold.loadRatio (inverseGap (lowest S) x a b) (chartWeight S B) x h=R h :=
    actual_loadRatio_eq S B x a b X A B₀ hv hDist h ⟨H.1,H.2.trans_le U'⟩
  have hRep : spectralDensity P =ᵐ[volume.restrict (Ioo lo hi)] FirstBandProfile.density R lo :=
    clamped_first_band_from_contact P (lowest S) (chartWeight S B) (inverseGap (lowest S) x a b)
      R M x lo hi M0 hLo hCut hRat
  have hp : p =ᵐ[volume] spectralDensity P := actual_mixed_density_representative S x a b δ X D G
  have hAe : p =ᵐ[volume.restrict (Ioo lo hi)] FirstBandProfile.density R lo := by
    filter_upwards [ae_restrict_of_ae (s:=Ioo lo hi) hp,hRep] with t A₁ A₂
    exact A₁.trans A₂
  have hW (t : ℝ) (T : t∈Ioo lo hi) :
      t*FirstBandProfile.density R lo t=FirstBandProfile.weight R lo t := by
    unfold FirstBandProfile.density
    field_simp [(hLo.trans T.1).ne']
  have hWeighted : weightedSpectralDensity p =ᵐ[volume.restrict (Ioo lo hi)]
      FirstBandProfile.weight R lo := by
    filter_upwards [hAe,ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=lo) (b:=hi))] with t E T
    unfold weightedSpectralDensity
    rw [E,hW t T]
  have hReg := MeasuredFullOptical.actual_measured_weighted_regular S x a b X A B₀ hv hDist
  have C₁ : ContinuousOn (weightedSpectralDensity p) (Ioo lo hi) :=
    compact_lipschitz_covers_open_interval _ lo hi fun l r H _=>(hReg l r (hLo.trans H)).2
  have C₂ : ContinuousOn (FirstBandProfile.weight R lo) (Ioo lo hi) :=
    compact_lipschitz_covers_open_interval _ lo hi fun l r H J=>
      FirstBandProfile.weight_regular R hRm lo hi l r hLo H J C hLip
  have E : weightedSpectralDensity p s=FirstBandProfile.weight R lo s :=
    Measure.eqOn_open_of_ae_eq hWeighted isOpen_Ioo C₁ C₂ W'
  have E₀ : p s=FirstBandProfile.density R lo s := by
    rw [←hW s W'] at E
    exact mul_left_cancel₀ hS.ne' E
  refine ⟨(MeasuredFullOptical.actual_full_lower_lip S M x a b δ s M0 X A B₀ D G hv hDist W'.1).1,?_⟩
  change (-2)*(pairLipValue p M s ((s-lo)/2)).im=_
  rw [pairLip_normalization,clampedPairAbsorption,E₀]
  exact FirstBandProfile.density_normalization R lo M s hLo W'.1

#print axioms actual_pair_first_window_lip_profile
end
end SAQG.Full.Dynamics.Section31
