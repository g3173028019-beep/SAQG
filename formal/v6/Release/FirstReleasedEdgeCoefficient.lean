import Release.MeasuredFirstPhase

/-! The local optical density of the same positive released inverse
has its actual first threshold coefficient, not merely the clamped cut
or the phase coefficient. -/
namespace SAQG.Release.FirstReleasedEdgeCoefficient
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.MeasuredFirstBranch SAQG.Release.MeasuredFirstOpening
open SAQG.Release.MeasuredFirstPhase SAQG.Release.MeasuredTimelike
open SAQG.Release.ReleasedAnalyticIdentity SAQG.Release.ReleasedOpenBand
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem same_response (P : PositiveShearMeasure) (M : ℝ) (z : ℂ) :
    clampedComplex P M z = pairResponseComplex P M z := by
  unfold clampedComplex pairResponseComplex
  rw [integral_const_mul]
  ring

omit [Nonempty ι] in
/-- Exact optical readout on the literal regular open-band radius from
the first-window Abel density, without presuming this radius agrees
with the fixed crossing radius used to take the edge limit. -/
private theorem first_band_lip_value (S : SpectralPort ι) (M x a b δ lo hi s : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hLo : 0 < lo)
    (p : ℝ → ℝ) (R : ℝ → ℝ) (hRm : Measurable R) (hpM : Measurable p)
    (hp : p =ᵐ[volume] spectralDensity (mixedExposureShearMeasure S x a b δ hx hd hg))
    (C : ℝ≥0) (hLip : LipschitzOnWith C R (Icc (0:ℝ) ((hi-lo)/4)))
    (hW : ∀ y ∈ Ioo lo hi, weightedSpectralDensity p y = FirstBandProfile.weight R lo y)
    (hs : s ∈ Ioo lo hi) :
    Tendsto (fun ε : ℝ => clampedComplex (mixedExposureShearMeasure S x a b δ hx hd hg)
      M (Boundary.denominator s ε 0)) (𝓝[>] (0:ℝ)) (𝓝 (bandLip p M lo hi s)) := by
  let r := bandRadius lo hi s
  have hr : 0 < r := by unfold r bandRadius; exact half_pos (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
  have hl : lo < s-r := by
    have h := min_le_left (s-lo) (hi-s)
    unfold r bandRadius
    linarith [hs.1]
  have hu : s+r < hi := by
    have h := min_le_right (s-lo) (hi-s)
    unfold r bandRadius
    linarith [hs.2]
  obtain ⟨L,hL⟩ := FirstBandProfile.weight_regular R hRm lo hi (s-r) (s+r) hLo hl hu C hLip
  have hS : s ∈ Icc (s-r) (s+r) := ⟨by linarith,by linarith⟩
  have hLoc (y : ℝ) (hy : |y-s| < r) :
      |weightedSpectralDensity p y-weightedSpectralDensity p s| ≤ (L:ℝ)*|y-s| := by
    have hJ : y ∈ Icc (s-r) (s+r) := by
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hy
      exact ⟨by linarith,by linarith⟩
    rw [hW y ⟨hl.trans_le hJ.1,hJ.2.trans_lt hu⟩,hW s hs]
    simpa only [Real.dist_eq] using hL.dist_le_mul y hJ s hS
  have hT := mixedPair_full_lowerLip S M x a b δ s r L hx hd hg p hpM hp hr L.2 hLoc
  exact hT.congr' (.of_forall fun ε => (same_response _ _ _).symm)

/-- Source rev:inverse and pw:edge on the actual released positive
measure: the exact first opening of its optical density has the finite
coefficient with |K_*| squared, not the phase's |K_*|. -/
theorem actual_first_released_density_edge (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i) (hDist : Function.Injective (baseGap S)) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia P M
    let lo := 4*lowest S x
    let hi := min (4*lowest S (x+min a b))
      ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2)
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (FirstBandProfile.density R lo) (spectralDensity P)
    ∃ N : Measure ℝ, (∀ᵐ y ∂N, 4*δ ≤ y) ∧
      (∀ z ∈ retardedDomain, Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
        (clampedComplex P M z)⁻¹ = ((F:ℂ)*z)⁻¹+∫ y, ((y:ℂ)+z)⁻¹ ∂N) ∧
      N.restrict (Ioo lo hi) =
        (volume.restrict (Ioo lo hi)).withDensity (fun s => ENNReal.ofReal (bandDensity p M lo hi s)) ∧
      ∃ Kstar : ℝ, Kstar < 0 ∧
        Tendsto (fun h : ℝ => bandDensity p M lo hi (lo+h)/(h*Real.sqrt h))
          (𝓝[>] (0:ℝ)) (𝓝 (M*Real.sqrt lo/(192*Real.pi^2*Kstar^2))) := by
  intro P F lo hi R p
  let r := (hi-lo)/4
  let p₀ := (Iic lo).piecewise (fun _ => (0:ℝ)) p
  let K := fun s => pairLipValue p₀ M s r
  obtain ⟨N,hN,hRet,_,hMeasure⟩ := actual_first_window_released S B M x a b δ hM hx ha hb hd hg hv hDist
  obtain ⟨hBand,hP,hCoef,_⟩ := actual_first_edge_observables S B M x a b δ hM hx ha hb hd hg hv hDist
  obtain ⟨Kstar,hKs,hAt,hK,_⟩ := actual_first_opening_phase S B M x a b δ hM hx ha hb hd hg hv hDist
  obtain ⟨hRm,_,⟨C,hLip⟩,_⟩ := lowest_ratio_regular S B x (min a b) hx (lt_min ha hb) hv hDist
  have hLt : hi ≤ 4*lowest S (x+min a b) := by unfold hi; exact min_le_left _ _
  have hSmall : (hi-lo)/4 ≤ lowest S (x+min a b)-lowest S x := by unfold lo; linarith
  have hLips : LipschitzOnWith C R (Icc (0:ℝ) ((hi-lo)/4)) :=
    hLip.mono (Icc_subset_Icc_right hSmall)
  have hLo' : 0 < lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
  have hLo : 0 < lo := by unfold lo; positivity
  have hr : 0 < r := div_pos (sub_pos.mpr hBand) (by norm_num)
  have hpM : Measurable p := (FirstBandProfile.density_measurable R hRm lo).piecewise
    measurableSet_Ioo (spectralDensity_measurable P)
  have hW (y : ℝ) (hy : y ∈ Ioo lo hi) :
      weightedSpectralDensity p y = FirstBandProfile.weight R lo y := by
    have he : p y = FirstBandProfile.density R lo y := Set.piecewise_eq_of_mem _ _ _ hy
    rw [weightedSpectralDensity,he,FirstBandProfile.density]
    field_simp [(hLo.trans hy.1).ne']
  have hEq : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), bandLip p M lo hi (lo+h) = K (lo+h) := by
    filter_upwards [Ioo_mem_nhdsGT hr] with h hh
    have hNbot : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    have hhs : lo+h ∈ Ioo lo hi := ⟨by linarith [hh.1],by unfold r at hh; linarith [hh.2]⟩
    have hRel : |lo+h-lo|<r := by rw [show lo+h-lo=h by ring,abs_of_pos hh.1]; exact hh.2
    exact tendsto_nhds_unique (first_band_lip_value S M x a b δ lo hi (lo+h) hx hd hg hLo
      p R hRm hpM hP C hLips hW hhs) (hAt (lo+h) hRel)
  have hDen : Tendsto (fun h : ℝ => (2*Real.pi)*Complex.normSq (K (lo+h)))
      (𝓝[>] (0:ℝ)) (𝓝 ((2*Real.pi)*(Kstar*Kstar))) := by
    have hD := (Complex.continuous_normSq.continuousAt.tendsto.comp hK).const_mul (2*Real.pi)
    simpa only [Function.comp_apply,Complex.normSq_ofReal] using hD
  have hNZ : (2*Real.pi)*(Kstar*Kstar) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (mul_ne_zero hKs.ne hKs.ne)
  have hLim := hCoef.div hDen hNZ
  have hConst : (M*Real.sqrt lo/(96*Real.pi))/((2*Real.pi)*(Kstar*Kstar)) =
      M*Real.sqrt lo/(192*Real.pi^2*Kstar^2) := by
    field_simp [Real.pi_ne_zero,hKs.ne]
    ring
  rw [hConst] at hLim
  refine ⟨N,hN,hRet,hMeasure,Kstar,hKs,hLim.congr' ?_⟩
  filter_upwards [hEq] with h he
  unfold bandDensity
  rw [he]
  change (clampedPairAbsorption p M (lo+h)/(h*Real.sqrt h))/
      (2*Real.pi*Complex.normSq (K (lo+h))) =
    (clampedPairAbsorption p M (lo+h)/(2*Real.pi*Complex.normSq (K (lo+h))))/(h*Real.sqrt h)
  simp only [div_eq_mul_inv]
  ring

#print axioms actual_first_released_density_edge

end
end SAQG.Release.FirstReleasedEdgeCoefficient
