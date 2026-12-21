import Release.Section32ActualCuspPVJoin
import Release.Section32ActualPhaseFromRealPV

/-! First-window derivative of the actual physical lower-lip phase.
The same prepared Abel profile, reduced weighted density and original
principal-value representative enter the full joined theorem. -/
namespace SAQG.Release.Section32
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal ENNReal
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredAllTimelike
open SAQG.Release.MeasuredFirstBranch SAQG.Release.MeasuredFirstOpening
open SAQG.Release.FirstBandOpeningBound SAQG.Release.ClosedFirstBandProfile
open SAQG.Release.PrincipalValue SAQG.Release.MetricContinuum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem original_actual_measured_first_phase_strict_derivative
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
    (ContDiffAt ℝ 1 (fun h=>principalValue (weightedSpectralDensity p₀) (lo+h) r) 0) ∧
      ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),0<deriv (polePhase (Threshold.normalizedLip K F)) (lo+h) := by
  intro P F lo hi R p p₀ r K
  obtain ⟨hBand,hP,_,_⟩ := actual_first_edge_observables S B M x a b δ hM hx ha hb hd hg hv hDist
  change lo<hi at hBand
  change p=ᵐ[volume] spectralDensity P at hP
  obtain ⟨hRm,_,⟨C,hLip⟩,_⟩ := lowest_ratio_regular S B x (min a b) hx (lt_min ha hb) hv hDist
  have hLt : hi ≤ 4*lowest S (x+min a b) := by unfold hi; exact min_le_left _ _
  have hSmall : r ≤ lowest S (x+min a b)-lowest S x := by unfold r lo; linarith
  have hLips : LipschitzOnWith C R (Icc (0:ℝ) r) := hLip.mono (Icc_subset_Icc_right hSmall)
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
  let f := weightedSpectralDensity p₀
  have fM : Measurable f := measurable_id.mul hpM₀
  have WF : Integrable (fun y=>f y/(1+|y|)) := weightedSpectralDensity_integrable_tail P p₀ hAE
  have Z (y : ℝ) (Y : y≤lo) : f y=0 := by simp [f,weightedSpectralDensity,hBelow y Y]
  have exactW (y : ℝ) (Y : y∈Ioo lo hi) : f y=FirstBandProfile.weight R lo y := by
    have pEq : p y = FirstBandProfile.density R lo y := Set.piecewise_eq_of_mem _ _ _ Y
    unfold f weightedSpectralDensity
    rw [hAbove y Y.1,pEq,FirstBandProfile.density]
    field_simp [(hLo.trans Y.1).ne']
  have hW (y : ℝ) (hy : y ∈ Icc (lo-2*r) (lo+2*r)) :
      f y=FirstBandProfile.weight R lo y := by
    by_cases hyl : y ≤ lo
    · rw [Z y hyl,profile_weight_zero_below R lo y hyl]
    · exact exactW y ⟨lt_of_not_ge hyl,hy.2.trans_lt hU⟩
  obtain ⟨L,hL⟩ := profile_weight_lipschitz_across R hRm (lo-2*r) lo hi hLo hBand C hLips
  have hL0 : LipschitzOnWith L f (Icc (lo-2*r) (lo+2*r)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [hW y hy,hW z hz]
    exact hL.dist_le_mul _ ⟨hy.1,hy.2.trans hU.le⟩ _ ⟨hz.1,hz.2.trans hU.le⟩
  let A : ℝ→ℝ := fun h=>Real.sqrt (lo+h)/(8*(lo+h))*FirstBandProfile.average R h
  have U : ContDiffAt ℝ 2 (FirstBandProfile.average R) 0 :=
    original_measured_abel_factor_every_finite_order S B x hx hv hDist 2
  have J : ContDiffAt ℝ 2 (fun h : ℝ=>lo+h) 0 := contDiffAt_const.add contDiffAt_id
  have j₀ : lo+(0:ℝ)≠0 := by simpa using hLo.ne'
  have j₁ : 8*(lo+(0:ℝ))≠0 := by rw [add_zero]; positivity
  have AC : ContDiffAt ℝ 2 A 0 := ((J.sqrt j₀).div (contDiffAt_const.mul J) j₁).mul U
  obtain ⟨O,ON,OC⟩ := AC.contDiffOn (m:=2) (by norm_num) (by simp)
  obtain ⟨ε,E,EE⟩ := Metric.mem_nhds_iff.1 ON
  let ρ := min (ε/8) ((hi-lo)/8)
  have ρp : 0<ρ := lt_min (by linarith) (by linarith)
  have ρ₁ : ρ≤ε/8 := min_le_left _ _
  have ρ₂ : ρ≤(hi-lo)/8 := min_le_right _ _
  have AC' : ContDiffOn ℝ 2 A (Ioo (-(4*ρ)) (4*ρ)) := by
    apply OC.mono
    intro y Y
    apply EE
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact abs_lt.2 ⟨by linarith [Y.1],by linarith [Y.2]⟩
  have prof (y : ℝ) (Y : y∈Ioo (lo-4*ρ) (lo+4*ρ)) :
      f y=openingCusp (y-lo)*A (y-lo) := by
    by_cases H : y≤lo
    · rw [Z y H]
      unfold openingCusp
      rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr H),mul_zero,zero_mul]
    · have P : y∈Ioo lo hi := ⟨lt_of_not_ge H,by linarith [Y.2]⟩
      rw [exactW y P]
      unfold openingCusp A FirstBandProfile.weight
      rw [show lo+(y-lo)=y by ring]
      ring
  have PV := actual_weighted_cusp_principalValue_C1 f A lo ρ r ρp hr fM WF Z AC' prof L hL0
  exact ⟨PV,original_measured_first_phase_if_real_pv_C1 S B M x a b δ hM hx ha hb hd hg hv hDist PV⟩

#print axioms original_actual_measured_first_phase_strict_derivative
end
end SAQG.Release.Section32
