import Release.ReleasedOpenBand
import Release.FirstBandProfile

/-! Exact first-`11` released measure from the local measured clamped
contact cut. The hypothesis is only the identification of the actual
measured clamped law on the literal open window with its isolated
loaded (11) contribution. No all-spectrum smoothness or prescribed
inverse density is used. -/
namespace SAQG.Release.FirstBandRelease
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.ReleasedOpenBand SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.MeasuredTimelike
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 550000

/-- The missing source-level equality, stated for the *actual* clamped
spectral measure rather than its released inverse. No assertion
is made at either endpoint or on the rest of the spectrum. -/
def MeasuredElevenCut (Q : PositiveShearMeasure) (lam q τ : ℝ → ℝ)
    (M x lo hi : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioo lo hi),
    ∃ d : Threshold.ContactWindowData lam q τ x (s-lo),
      clampedPairAbsorption (spectralDensity Q) M s =
        Threshold.contactWindowCut lam q x lo M (s-lo) d.tmax

private def representative (Q : PositiveShearMeasure) (R : ℝ → ℝ) (lo hi : ℝ) : ℝ → ℝ :=
  (Ioo lo hi).piecewise (FirstBandProfile.density R lo) (spectralDensity Q)

private theorem representative_eq_density (Q : PositiveShearMeasure) (R : ℝ → ℝ)
    {lo hi s : ℝ} (hs : s ∈ Ioo lo hi) :
    representative Q R lo hi s = FirstBandProfile.density R lo s :=
  Set.piecewise_eq_of_mem _ _ _ hs

theorem clamped_first_band_from_contact (Q : PositiveShearMeasure) (lam q τ R : ℝ → ℝ)
    (M x lo hi : ℝ) (hM : 0 < M) (hlo : 0 < lo)
    (hCut : MeasuredElevenCut Q lam q τ M x lo hi)
    (hR : ∀ h ∈ Ioo (0:ℝ) ((hi-lo)/4), Threshold.loadRatio τ q x h = R h) :
    spectralDensity Q =ᵐ[volume.restrict (Ioo lo hi)] FirstBandProfile.density R lo := by
  filter_upwards [hCut,ae_restrict_mem (μ := volume) (s := Ioo lo hi) measurableSet_Ioo] with s hs hs'
  obtain ⟨d,hd⟩ := hs
  have hb : Threshold.contactWindowCut lam q x lo M (s-lo) d.tmax =
      Threshold.firstWindowCut (Threshold.loadRatio τ q x) lo M (s-lo) :=
    Threshold.contact_cut_change_variable lam q τ x lo M (s-lo) d.tmax
      d.deriv d.nonneg d.image d.inj d.inverse
  have hL : Threshold.firstWindowCut (Threshold.loadRatio τ q x) lo M (s-lo) =
      Threshold.firstWindowCut R lo M (s-lo) := by
    unfold Threshold.firstWindowCut
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    have hs'' : s < hi := hs'.2
    change y*Threshold.loadRatio τ q x y/Real.sqrt (s-lo-4*y) =
      y*R y/Real.sqrt (s-lo-4*y)
    rw [hR y ⟨hy.1,hy.2.trans (by linarith)⟩]
  have hn := FirstBandProfile.density_normalization R lo M s hlo hs'.1
  rw [hb,hL,← hn] at hd
  unfold clampedPairAbsorption at hd
  have hs₀ : 0 < s := hlo.trans hs'.1
  exact mul_left_cancel₀ (ne_of_gt (by positivity : 0 < (2*Real.pi*(M/(32*Real.pi^2)))*s^2)) hd

private theorem representative_ae (Q : PositiveShearMeasure) (R : ℝ → ℝ) (lo hi : ℝ)
    (hRep : spectralDensity Q =ᵐ[volume.restrict (Ioo lo hi)] FirstBandProfile.density R lo) :
    representative Q R lo hi =ᵐ[volume] spectralDensity Q := by
  have hE := (ae_restrict_iff' measurableSet_Ioo).1 hRep
  filter_upwards [hE] with s hs
  by_cases h : s ∈ Ioo lo hi
  · rw [representative_eq_density Q R h,← hs h]
  · exact Set.piecewise_eq_of_notMem _ _ _ h

private theorem representative_regularity (Q : PositiveShearMeasure) (R : ℝ → ℝ)
    (lo hi η : ℝ) (hlo : 0 < lo) (hb : lo < hi) (hη₀ : 0 < η) (hRm : Measurable R)
    (C : ℝ≥0) (hR : LipschitzOnWith C R (Icc (0:ℝ) ((hi-lo)/4)))
    (hη : ∀ h ∈ Ioo (0:ℝ) ((hi-lo)/4), η ≤ R h) :
    OpenBand (representative Q R lo hi) lo hi := by
  refine ⟨hlo,hb,?_,?_⟩
  · intro s hs
    rw [representative_eq_density Q R hs]
    exact FirstBandProfile.density_positive R hRm lo hi s η hlo hs hη₀ C hR hη
  · intro l r hl hlr hr
    obtain ⟨L,hL⟩ := FirstBandProfile.weight_regular R hRm lo hi l r hlo hl hr C hR
    refine ⟨L,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro s hs t ht
    have hx (u : ℝ) (hu : u ∈ Icc l r) : weightedSpectralDensity (representative Q R lo hi) u =
        FirstBandProfile.weight R lo u := by
      have hu' : u ∈ Ioo lo hi := ⟨hl.trans_le hu.1,hu.2.trans_lt hr⟩
      unfold weightedSpectralDensity
      rw [representative_eq_density Q R hu']
      unfold FirstBandProfile.density
      field_simp [(hlo.trans hu'.1).ne']
    rw [hx s hs,hx t ht]
    exact hL.dist_le_mul s hs t ht

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual same-`N` first-window measure, with the physical cutoff
(s_*=4\lambda_1(x)) and upper endpoint
`min (4 λ₁ (x+min(a,b))) ((√λ₁(x)+μ₂(x))²)`.
Only the genuine matched clamped (11) opening data are inputs. -/
theorem physical_first_eleven_released (S : SpectralPort ι)
    (lam q τ R μ₂ : ℝ → ℝ) (M x a b δ η : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hRm : Measurable R) (hη₀ : 0 < η) (hLam : 0 < lam x) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia Q M
    let lo := 4*lam x
    let hi := min (4*lam (x+min a b)) ((Real.sqrt (lam x) + μ₂ x)^2)
    let p := representative Q R lo hi
    lo < hi →
    MeasuredElevenCut Q lam q τ M x lo hi →
    (∀ h ∈ Ioo (0:ℝ) ((hi-lo)/4), Threshold.loadRatio τ q x h = R h) →
    (∃ C : ℝ≥0, LipschitzOnWith C R (Icc (0:ℝ) ((hi-lo)/4))) →
    (∀ h ∈ Ioo (0:ℝ) ((hi-lo)/4), η ≤ R h) →
    ∃ N : Measure ℝ,
      (∀ᵐ y ∂N, 4*δ ≤ y) ∧
      (∀ z ∈ retardedDomain, Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
        (clampedComplex Q M z)⁻¹ = ((F:ℂ)*z)⁻¹+∫ y, ((y:ℂ)+z)⁻¹ ∂N) ∧
      (∀ s ∈ Ioo lo hi, N {s} = 0) ∧
      N.restrict (Ioo lo hi) =
        (volume.restrict (Ioo lo hi)).withDensity (fun s => ENNReal.ofReal (bandDensity p M lo hi s)) := by
  intro Q F lo hi p hband hCut hRat hLip hη
  obtain ⟨C, hLip⟩ := hLip
  have hlo : 0 < lo := by unfold lo; positivity
  have hp : p =ᵐ[volume] spectralDensity Q :=
    representative_ae Q R lo hi (clamped_first_band_from_contact Q lam q τ R M x lo hi hM hlo hCut hRat)
  have hm : Measurable p := (FirstBandProfile.density_measurable R hRm lo).piecewise
    measurableSet_Ioo (spectralDensity_measurable Q)
  have hReg := representative_regularity Q R lo hi η hlo hband hη₀ hRm C hLip hη
  exact physical_open_band_measure S M x a b δ lo hi hM hx ha hb hd hg p hm hp hReg

#print axioms clamped_first_band_from_contact
#print axioms physical_first_eleven_released

end
end SAQG.Release.FirstBandRelease
