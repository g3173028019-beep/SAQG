import Release.Section32ActualMeasuredPhasePositive

/-! The original sign contradiction now uses the same actual clamped
measure and derived first-window phase derivative. The massive spin-two
determinant/cut identity belongs to the specified bare metric-only
quantization premise; no general curved quantum functional measure
is inferred from the material inverse. -/
namespace SAQG.Release.Section32
open Set Filter MeasureTheory
open scoped Topology
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredFirstBranch
open SAQG.Release.MetricContinuum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem first_window_cut_derives_negative_from_positive_phase
    (ξ' : ℝ→ℝ) (a : ℝ)
    (P : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),0<ξ' (a+h)) :
    ∃ ε>0,∀ s∈Ioo (4*a) (4*(a+ε)),∀ (W : ℝ→ℝ→ℝ) (Δ : ℝ→ℂ),
      MetricOnlyCutLaw ξ' W Δ a s →
      IntegrableOn (fun t=>W s t*ξ' t) (Ioo a (s/4)) →
      (∀ t∈Ioo a (s/4),0≤W s t) →
      (∃ l r : ℝ, l<r ∧ a≤l ∧ r≤s/4 ∧ ∀ t∈Ioo l r,0<W s t) →
      2*(Δ s).im<0 := by
  obtain ⟨e,E,EE⟩ := Metric.mem_nhdsWithin_iff.mp P
  refine ⟨e,E,?_⟩
  intro s S W Δ cut I W₀ Wpos
  have pos (t : ℝ) (T : t∈Ioo a (s/4)) : 0<ξ' t := by
    have h : t-a∈Metric.ball (0:ℝ) e ∩ Ioi 0 := by
      have S' : s<4*(a+e) := S.2
      have T' : a<t ∧ t<s/4 := T
      exact ⟨by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (sub_pos.mpr T'.1)]
        linarith [S',T'.2],sub_pos.mpr T'.1⟩
    have z := EE h
    change 0<ξ' (a+(t-a)) at z
    rwa [show a+(t-a)=t by ring] at z
  obtain ⟨l,r,L,AL,RS,WW⟩ := Wpos
  exact first_window_metric_cut_negative ξ' W Δ a s l r L AL RS cut I W₀
    (fun t T=>(pos t T).le) WW
    (fun t T=>pos t ⟨AL.trans_lt T.1,T.2.trans_le RS⟩)

theorem original_actual_first_window_metric_only_exclusion
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia P M
    let lo := 4*lowest S x
    let hi := min (4*lowest S (x+min a b))
      ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2)
    let R := fun h=>regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (FirstBandProfile.density R lo) (spectralDensity P)
    let p₀ := (Iic lo).piecewise (fun _ => (0:ℝ)) p
    let r := (hi-lo)/4
    let K := fun s=>pairLipValue p₀ M s r
    let ξ' := deriv (polePhase (Threshold.normalizedLip K F))
    ∃ ε>0,∀ s∈Ioo (4*lo) (4*(lo+ε)),∀ (W : ℝ→ℝ→ℝ) (Δ : ℝ→ℂ),
      MetricOnlyCutLaw ξ' W Δ lo s →
      IntegrableOn (fun t=>W s t*ξ' t) (Ioo lo (s/4)) →
      (∀ t∈Ioo lo (s/4),0≤W s t) →
      (∃ l r : ℝ, l<r ∧ lo≤l ∧ r≤s/4 ∧ ∀ t∈Ioo l r,0<W s t) →
      2*(Δ s).im<0 := by
  intro P F lo hi R p p₀ r K ξ'
  exact first_window_cut_derives_negative_from_positive_phase ξ' lo
    (original_actual_measured_first_phase_strict_derivative S B M x a b δ hM hx ha hb hd hg hv hDist).2

#print axioms first_window_cut_derives_negative_from_positive_phase
#print axioms original_actual_first_window_metric_only_exclusion
end
end SAQG.Release.Section32
