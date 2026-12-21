import Release.HalfLineOptical
import Release.MeasuredFirstPhase
import Release.ReleasedDensityTail

/-! The single chosen optical representative has the precise manuscript
edge and high-energy laws pointwise; they are transferred by equality
of the true complex limits, not by equality of two RN versions a.e. -/
namespace SAQG.Release.HalfLineOpticalEnds
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.HalfLineOptical SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.MeasuredRealBoundary SAQG.Release.MeasuredTimelike
open SAQG.Release.MeasuredFirstPhase SAQG.Release.MeasuredFirstOpening
open SAQG.Release.MeasuredFirstBranch SAQG.Release.ReleasedDensityTail
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1350000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The exact released first-opening coefficient and the actual finite
negative clamped threshold trace, for the same half-line functions. -/
theorem halfLine_first_edge (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S)) :
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    let K := fixedLip p M lo
    let n := halfDensity p M lo
    ∃ Ks : ℝ, Ks < 0 ∧
      Tendsto (fun h : ℝ => K (lo+h)) (𝓝[>] (0:ℝ)) (𝓝 (Ks:ℂ)) ∧
      Tendsto (fun h : ℝ => n (lo+h)/(h*Real.sqrt h))
        (𝓝[>] (0:ℝ)) (𝓝 (M*Real.sqrt lo/(192*Real.pi^2*Ks^2))) := by
  intro p lo K n
  let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
  let hi := min (4*lowest S (x+min a b))
    ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2)
  let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
  let p₁ := (Ioo lo hi).piecewise (FirstBandProfile.density R lo) (spectralDensity Q)
  let p₀ := (Iic lo).piecewise (fun _ => (0:ℝ)) p₁
  let r := (hi-lo)/4
  let Kedge := fun s => pairLipValue p₀ M s r
  obtain ⟨hBand,_,hCoef,_⟩ := actual_first_edge_observables S B M x a b δ hM hx ha hb hδ hg hv hd
  obtain ⟨Ks,hKs,hAt,hK,_⟩ := actual_first_opening_phase S B M x a b δ hM hx ha hb hδ hg hv hd
  have hr : 0 < r := div_pos (sub_pos.mpr hBand) (by norm_num)
  have hE (h : ℝ) (hh : h ∈ Ioo (0:ℝ) r) : Kedge (lo+h) = K (lo+h) := by
    have hNB : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    have h₁ : |lo+h-lo|<r := by rw [show lo+h-lo=h by ring,abs_of_pos hh.1]; exact hh.2
    have h₂ : 4*lowest S x < lo+h := by change lo<lo+h; linarith [hh.1]
    exact tendsto_nhds_unique (hAt _ h₁)
      (actual_fixed_lip S M x a b δ _ hM hx ha hb hδ hg hv hd h₂).1
  have hEq : (fun h : ℝ => Kedge (lo+h)) =ᶠ[𝓝[>] (0:ℝ)] (fun h => K (lo+h)) := by
    have hJ : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h ∈ Ioo (0:ℝ) r := Ioo_mem_nhdsGT hr
    exact hJ.mono fun h hh => hE h hh
  have hTrace : Tendsto (fun h : ℝ => K (lo+h)) (𝓝[>] (0:ℝ)) (𝓝 (Ks:ℂ)) :=
    hK.congr' hEq
  have hDen : Tendsto (fun h : ℝ => (2*Real.pi)*Complex.normSq (Kedge (lo+h)))
      (𝓝[>] (0:ℝ)) (𝓝 ((2*Real.pi)*(Ks*Ks))) := by
    have H := (Complex.continuous_normSq.continuousAt.tendsto.comp hK).const_mul (2*Real.pi)
    simpa only [Function.comp_apply,Complex.normSq_ofReal] using H
  have hNZ : (2*Real.pi)*(Ks*Ks) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (mul_ne_zero hKs.ne hKs.ne)
  have hLim := hCoef.div hDen hNZ
  have hConst : (M*Real.sqrt lo/(96*Real.pi))/((2*Real.pi)*(Ks*Ks)) =
      M*Real.sqrt lo/(192*Real.pi^2*Ks^2) := by
    field_simp [Real.pi_ne_zero,hKs.ne]
    ring
  rw [hConst] at hLim
  refine ⟨Ks,hKs,hTrace,hLim.congr' ?_⟩
  have hJ : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h ∈ Ioo (0:ℝ) r := Ioo_mem_nhdsGT hr
  filter_upwards [hJ] with h hh
  have hs : lo < lo+h := by linarith [hh.1]
  have hp₀ : p₀ (lo+h) = p₁ (lo+h) := Set.piecewise_eq_of_notMem _ _ _
    (show lo+h ∉ Iic lo from hs.not_ge)
  have hn : n (lo+h) = clampedPairAbsorption p₁ M (lo+h)/
      (2*Real.pi*Complex.normSq (Kedge (lo+h))) := by
    change halfDensity p M lo (lo+h) = _
    rw [halfDensity,ite_eq_left hs,opticalOfLip]
    change (-2*(K (lo+h)).im)/(2*Real.pi*Complex.normSq (K (lo+h))) = _
    rw [← hE h hh]
    change (-2*(pairLipValue p₀ M (lo+h) r).im)/_ = _
    rw [pairLip_normalization]
    unfold clampedPairAbsorption
    rw [hp₀]
  change (clampedPairAbsorption p₁ M (lo+h)/(h*Real.sqrt h))/
      (2*Real.pi*Complex.normSq (Kedge (lo+h))) = n (lo+h)/(h*Real.sqrt h)
  rw [hn]
  simp only [div_eq_mul_inv]
  ring

/-- The same one-radius lip agrees pointwise with the high-energy
representation where both actual limits are established. This also
aligns the exact absorption numerators, using the imaginary parts. -/
theorem halfLine_high_overlap (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i)
    (hd : Function.Injective (baseGap S)) (hs : 4*lowest S x < s)
    (hH : 16*MixedKernelLog.ceilingMass S (x+a+b) < s) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    let Kh := fullLip Q (actualSamples S x a b) (MixedKernelLog.ceilingMass S (x+a+b)) M s
    fixedLip p M lo s = Kh ∧
    halfDensity p M lo s = highClampedAbsorption S M x a b s/(2*Real.pi*Complex.normSq Kh) := by
  intro Q p lo Kh
  have hNB : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hE : fixedLip p M lo s = Kh := tendsto_nhds_unique
    (actual_fixed_lip S M x a b δ _ hM hx ha hb hδ hg hv hd hs).1
    (physical_full_high_lowerLip S M x a b δ s hx ha.le hb.le hδ hg hH)
  have hlo : 0 < lo := by
    have h : 0 < lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
    unfold lo
    positivity
  have hPos : 0 < s := hlo.trans hs
  refine ⟨hE,?_⟩
  rw [halfDensity,ite_eq_left hs,opticalOfLip,hE]
  have hI := fullLip_imaginary_exact Q (actualSamples S x a b)
    (MixedKernelLog.ceilingMass S (x+a+b)) M s hPos.ne'
  change Kh.im = _ at hI
  rw [hI]
  unfold highClampedAbsorption
  ring

theorem halfLine_high_limits (S : SpectralPort ι) (M x a b δ m : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i)
    (hd : Function.Injective (baseGap S)) (hm : 0 < m) :
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    let K := fixedLip p M lo
    let n := halfDensity p M lo
    Tendsto (fun s => (K s).re/Real.log (s/m)) atTop (𝓝 (M*a*b/(16*Real.pi^2))) ∧
    Tendsto (fun s => (Real.log (s/m))^2*n s) atTop (𝓝 (16*Real.pi^2/(M*a*b))) := by
  intro p lo K n
  let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
  let U := MixedKernelLog.ceilingMass S (x+a+b)
  let Kh := fullLip Q (actualSamples S x a b) U M
  have hE : ∀ᶠ s : ℝ in atTop, K s = Kh s ∧
      n s = highClampedAbsorption S M x a b s/(2*Real.pi*Complex.normSq (Kh s)) := by
    filter_upwards [eventually_gt_atTop lo,eventually_gt_atTop (16*U)] with s hs hH
    exact halfLine_high_overlap S M x a b δ s hM hx ha hb hδ hg hv hd hs hH
  have hReal := physical_real_lip_log_coefficient S M x a b δ m hM.le hx ha.le hb.le hδ hg hm
  have hDensity := physical_released_density_tail S M x a b δ m hM hx ha hb hδ hg hm
  refine ⟨hReal.congr' ?_,hDensity.congr' ?_⟩
  · exact hE.mono fun s hs => by change (Kh s).re/_ = (K s).re/_; rw [hs.1]
  · exact hE.mono fun s hs => by
      change (Real.log (s/m))^2*(highClampedAbsorption S M x a b s/
        (2*Real.pi*Complex.normSq (Kh s))) = (Real.log (s/m))^2*n s
      rw [hs.2]

#print axioms halfLine_first_edge
#print axioms halfLine_high_overlap
#print axioms halfLine_high_limits
end
end SAQG.Release.HalfLineOpticalEnds
