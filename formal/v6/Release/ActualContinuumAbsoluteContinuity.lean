import Release.ReleasedRetardedStrip
import Release.MeasuredContinuumLowerBound
import Release.OnePhysicalEdge

/-! No singular positive released component above the actual first
threshold. Construct the physical local Poisson bounds from the true
clamped spectral sampler and use uniqueness of the true inverse. -/
namespace SAQG.Release.ActualContinuumAbsoluteContinuity
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredAllTimelike SAQG.Release.MeasuredContinuumLowerBound
open SAQG.Release.MeasuredTimelike SAQG.Release.ReleasedIntervalInversion
open SAQG.Release.ReleasedAnalyticIdentity SAQG.Release.ReleasedMeasureUnique
open SAQG.Release.ReleasedRetardedStrip
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_positive_released_continuum_ac (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (hv : ∀ i, 0<S.w i) (hDist : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia Q M
    let lo := 4*lowest S x
    ∃! N : Measure ℝ, RetardedPresentation Q M F N ∧
      (∀ᵐ t ∂N, 4*δ≤t) ∧ N {lo}=0 ∧
      N.restrict (Ioi lo) ≪ volume ∧ (∀ s>lo, N {s}=0) := by
  intro Q F lo
  obtain ⟨_,_,_,N,hgap,hC,hEdge⟩ :=
    SAQG.Release.MeasuredFirstOpening.actual_first_edge_observables S B M x a b δ
      hM hx ha hb hd hg hv hDist
  have hN : ∀ᵐ t ∂N, 0≤t := hgap.mono fun _ ht => (by positivity : 0≤4*δ).trans ht
  have hTail : Integrable (fun y : ℝ => (y+1)⁻¹) N := by
    have hC₁ := (hC 1 (Or.inl (show 0 < (1:ℂ).re by norm_num))).1
    apply (Complex.reCLM.integrable_comp hC₁).congr
    exact ae_of_all _ fun t => by simp [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_inv]
  haveI : IsLocallyFiniteMeasure N := weightedTail_locallyFinite N hN hTail
  have hR : RetardedPresentation Q M F N := ⟨hN,hC⟩
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg).1
  have hPos : 0<lowest S x := by
    rw [lowest_eq S x hx]
    exact (loadedPort S x hx).positive _
  have hLo : 0<lo := by unfold lo; positivity
  have hμ : Q.mu=volume.withDensity (actualClampedDensityENNReal S x a b) :=
    actual_mixed_measure_density S x a b δ hx hd hg
  have hAC : N.restrict (Ioi lo) ≪ volume := by
    apply released_ac_above_actual_edge Q M F lo hM hF hLo
      (actualClampedDensityENNReal S x a b) hμ _ N hR
    intro l r hl hlr
    exact actual_clamped_density_uniform_floor S B x a b l r hx ha hb hv hDist hl hlr.le
  have hAtom (s : ℝ) (hs : lo<s) : N {s}=0 := by
    have H : (N.restrict (Ioi lo)) {s}=0 := hAC (by simp)
    rw [Measure.restrict_apply (measurableSet_singleton s),singleton_inter_of_mem hs] at H
    exact H
  refine ⟨N,⟨hR,hgap,hEdge,hAC,hAtom⟩,?_⟩
  intro J hJ
  exact retarded_presentation_unique Q M F J N hJ.1 hR

#print axioms actual_positive_released_continuum_ac
end
end SAQG.Release.ActualContinuumAbsoluteContinuity
