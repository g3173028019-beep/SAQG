import Release.MeasuredFirstBranch
import Release.FirstBandOpeningBound
import Release.FirstOpeningCoefficient

/-! The actual first-band density, physical opening coefficient and
the lower-edge released no-atom property. The a.e. RN representative
is not evaluated at individual points without the explicit replacement
by the physical Abel profile. -/
namespace SAQG.Release.MeasuredFirstOpening
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.MeasuredFirstBranch SAQG.Release.FirstBandContactMeasure
open SAQG.Release.FirstBandRelease SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.FirstBandOpeningBound SAQG.Release.MeasuredTimelike
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1050000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Source pw:edge leading coefficient, and the actual inverse measure
has no mass at the lower endpoint. This does not infer continuity of
the on-cut real boundary from the fixed-energy vertical edge limit. -/
theorem actual_first_edge_observables (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i) (hDist : Function.Injective (baseGap S)) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia P M
    let lo := 4*lowest S x
    let hi := min (4*lowest S (x+min a b))
      ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2)
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (FirstBandProfile.density R lo) (spectralDensity P)
    lo < hi ∧ p =ᵐ[volume] spectralDensity P ∧
      Tendsto (fun h : ℝ => clampedPairAbsorption p M (lo+h)/(h*Real.sqrt h))
        (𝓝[>] (0:ℝ)) (𝓝 (M*Real.sqrt lo/(96*Real.pi))) ∧
      ∃ N : Measure ℝ, (∀ᵐ y ∂N, 4*δ ≤ y) ∧
        (∀ z ∈ retardedDomain, Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
          (clampedComplex P M z)⁻¹ = ((F:ℂ)*z)⁻¹+∫ y, ((y:ℂ)+z)⁻¹ ∂N) ∧
        N {lo} = 0 := by
  intro P F lo hi R p
  let j₂ := secondIndex S B x hx
  have hBand : lo < hi := physical_first_window_nonempty S B x a b hx ha hb hv hDist
  have hPos : 0 < lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
  have hLo : 0 < lo := by unfold lo; positivity
  obtain ⟨hRm,hR0,⟨C,hLip⟩,⟨η,hη,hLower⟩⟩ := lowest_ratio_regular S B x (min a b) hx
    (lt_min ha hb) hv hDist
  have hLt : hi ≤ 4*lowest S (x+min a b) := by
    unfold hi
    exact min_le_left _ _
  have hSmall : (hi-lo)/4 ≤ lowest S (x+min a b)-lowest S x := by unfold lo; linarith
  have hLips : LipschitzOnWith C R (Icc (0:ℝ) ((hi-lo)/4)) :=
    hLip.mono (Icc_subset_Icc_right hSmall)
  have hCut : MeasuredElevenCut P (lowest S) (chartWeight S B) (inverseGap (lowest S) x a b)
      M x lo hi :=
    clamped_eleven_from_actual_matrix S B M x a b δ hx ha hb hd hg hv hDist j₂
      (secondIndex_spec S B x hx).2
  have hRat (h : ℝ) (hh : h ∈ Ioo (0:ℝ) ((hi-lo)/4)) :
      Threshold.loadRatio (inverseGap (lowest S) x a b) (chartWeight S B) x h = R h :=
    actual_loadRatio_eq S B x a b hx ha hb hv hDist h ⟨hh.1,hh.2.trans_le hSmall⟩
  have hRep : spectralDensity P =ᵐ[volume.restrict (Ioo lo hi)] FirstBandProfile.density R lo :=
    clamped_first_band_from_contact P (lowest S) (chartWeight S B) (inverseGap (lowest S) x a b)
      R M x lo hi hM hLo hCut hRat
  have hpEq (y : ℝ) (hy : y ∈ Ioo lo hi) : p y = FirstBandProfile.density R lo y :=
    Set.piecewise_eq_of_mem _ _ _ hy
  have hp : p =ᵐ[volume] spectralDensity P := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hRep] with y hy
    by_cases hm : y ∈ Ioo lo hi
    · exact (hpEq y hm).trans (hy hm).symm
    · exact Set.piecewise_eq_of_notMem _ _ _ hm
  have hCoeff := FirstOpeningCoefficient.first_profile_absorption_edge R p lo hi M hLo hBand
    hRm hR0 C hLips hpEq
  exact ⟨hBand,hp,hCoeff,actual_opening_no_atom S M x a b δ hi hM hx ha hb hd hg
    R hRm C hBand hLips hRep⟩

#print axioms actual_first_edge_observables

end
end SAQG.Release.MeasuredFirstOpening
