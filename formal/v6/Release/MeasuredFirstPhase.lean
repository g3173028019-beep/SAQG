import Release.MeasuredOpeningLip

/-! The actual first-opening phase from the same mixed clamped response.
The measured spectral profile is set to its actual zero below support,
and the nonzero negative edge input is a proved moving timelike limit. -/
namespace SAQG.Release.MeasuredFirstPhase
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredAllTimelike
open SAQG.Release.MeasuredFirstBranch SAQG.Release.MeasuredFirstOpening
open SAQG.Release.FirstBandOpeningBound SAQG.Release.ClosedFirstBandProfile
open SAQG.Release.MeasuredOpeningLip
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1100000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Real and imaginary lower-lip response and the actual first-opening
phase coefficient, without a separate assumed real-edge continuity. -/
theorem actual_first_opening_phase (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i) (hDist : Function.Injective (baseGap S)) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia P M
    let lo := 4*lowest S x
    let hi := min (4*lowest S (x+min a b))
      ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2)
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (FirstBandProfile.density R lo) (spectralDensity P)
    let p₀ := (Iic lo).piecewise (fun _ => (0:ℝ)) p
    let r := (hi-lo)/4
    let K := fun s => pairLipValue p₀ M s r
    ∃ Kstar : ℝ, Kstar < 0 ∧
      (∀ s : ℝ, |s-lo| < r →
        Tendsto (fun ε : ℝ => clampedComplex P M (Boundary.denominator s ε 0))
          (𝓝[>] (0:ℝ)) (𝓝 (K s))) ∧
      Tendsto (fun h : ℝ => K (lo+h)) (𝓝[>] (0:ℝ)) (𝓝 (Kstar:ℂ)) ∧
      MetricContinuum.FirstWindowThreshold (Threshold.normalizedLip K F) lo M Kstar := by
  intro P F lo hi R p p₀ r K
  obtain ⟨hBand,hP,hCoef,_⟩ := actual_first_edge_observables S B M x a b δ hM hx ha hb hd hg hv hDist
  obtain ⟨hRm,_,⟨C,hLip⟩,_⟩ := lowest_ratio_regular S B x (min a b) hx (lt_min ha hb) hv hDist
  have hLt : hi ≤ 4*lowest S (x+min a b) := by unfold hi; exact min_le_left _ _
  have hSmall : r ≤ lowest S (x+min a b)-lowest S x := by unfold r lo; linarith
  have hLips : LipschitzOnWith C R (Icc (0:ℝ) ((hi-lo)/4)) :=
    hLip.mono (Icc_subset_Icc_right hSmall)
  have hSupp : ∀ᵐ y ∂P.mu, lo < y := actual_lowest_support S x a b δ hx hd hg
  have hMu := actual_mixed_measure_density S x a b δ hx hd hg
  have hS : ∀ᵐ y ∂volume, actualClampedDensityENNReal S x a b y ≠ 0 → lo<y := by
    apply (ae_withDensity_iff (actualClampedDensity_measurable S x a b)).mp
    rw [← hMu]
    exact hSupp
  have hRN := actual_mixed_density_representative S x a b δ hx hd hg
  have hBelow (y : ℝ) (hy : y ≤ lo) : p₀ y = 0 :=
    Set.piecewise_eq_of_mem _ _ _ hy
  have hAbove (y : ℝ) (hy : lo < y) : p₀ y = p y :=
    Set.piecewise_eq_of_notMem _ _ _ (not_le_of_gt hy)
  have hAE : p₀ =ᵐ[volume] spectralDensity P := by
    filter_upwards [hP,hS,hRN] with y hpy hsy hry
    by_cases hy : y ≤ lo
    · have hZ : actualClampedDensityENNReal S x a b y = 0 := by
        by_contra hne
        exact (not_lt_of_ge hy) (hsy hne)
      rw [hBelow y hy,← hry,hZ,ENNReal.toReal_zero]
    · exact (hAbove y (lt_of_not_ge hy)).trans hpy
  have hpM : Measurable p := (FirstBandProfile.density_measurable R hRm lo).piecewise
    measurableSet_Ioo (spectralDensity_measurable P)
  have hpM₀ : Measurable p₀ := measurable_const.piecewise measurableSet_Iic hpM
  have hPos : 0 < lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
  have hLo : 0 < lo := by unfold lo; positivity
  have hr : 0 < r := div_pos (sub_pos.mpr hBand) (by norm_num)
  have hU : lo+2*r < hi := by unfold r; linarith
  have hW (y : ℝ) (hy : y ∈ Icc (lo-2*r) (lo+2*r)) :
      weightedSpectralDensity p₀ y = FirstBandProfile.weight R lo y := by
    by_cases hyl : y ≤ lo
    · rw [weightedSpectralDensity,hBelow y hyl,mul_zero,profile_weight_zero_below R lo y hyl]
    · have hhy : y ∈ Ioo lo hi := ⟨lt_of_not_ge hyl,hy.2.trans_lt hU⟩
      have he : p y = FirstBandProfile.density R lo y := Set.piecewise_eq_of_mem _ _ _ hhy
      rw [weightedSpectralDensity,hAbove y hhy.1,he,FirstBandProfile.density]
      field_simp [(hLo.trans hhy.1).ne']
  obtain ⟨L,hL⟩ := profile_weight_lipschitz_across R hRm (lo-2*r) lo hi hLo hBand C hLips
  have hL0 : LipschitzOnWith L (weightedSpectralDensity p₀) (Icc (lo-2*r) (lo+2*r)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [hW y hy,hW z hz]
    exact hL.dist_le_mul _ ⟨hy.1,hy.2.trans hU.le⟩ _ ⟨hz.1,hz.2.trans hU.le⟩
  have hZero : weightedSpectralDensity p₀ lo = 0 := by rw [weightedSpectralDensity,hBelow lo le_rfl,mul_zero]
  obtain ⟨Ks,hKs,hAt,hK⟩ :=
    actual_moving_pair_lip_edge S M x a b δ lo r hM hx ha hb hd hg hLo hr
      p₀ hpM₀ L hZero hL0 hAE hSupp
  have hF : 0 < F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg).1
  have hIm : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), clampedPairAbsorption p₀ M (lo+h) = -2*(K (lo+h)).im :=
    .of_forall fun h => (pairLip_normalization p₀ M (lo+h) r).symm
  have hCoef₀ : Tendsto (fun h : ℝ => clampedPairAbsorption p₀ M (lo+h)/(h*Real.sqrt h))
      (𝓝[>] (0:ℝ)) (𝓝 (M*Real.sqrt lo/(96*Real.pi))) := by
    apply hCoef.congr'
    filter_upwards [show ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0<h from self_mem_nhdsWithin] with h hh
    unfold clampedPairAbsorption
    rw [hAbove (lo+h) (by linarith)]
  exact ⟨Ks,hKs,hAt,hK,Threshold.exact_first_window_phase K (clampedPairAbsorption p₀ M)
    lo M F Ks hLo hM hF hKs hK hIm hCoef₀⟩

#print axioms actual_first_opening_phase

end
end SAQG.Release.MeasuredFirstPhase
