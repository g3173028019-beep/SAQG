import Release.Section33ActualAbsoluteMoments
import Release.ActualReleasedSpectrumDensity

/-! Transfer the absolute moments to the same independently constructed
positive released measure. Its optical density is not an assumed proxy. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter MeasureTheory Complex
open scoped ENNReal Topology
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.RecordBandOptics 
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredAllTimelike
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.ReleasedMeasureUnique

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_actual_released_cubic_moments_finite (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S))
    (N : Measure ℝ)
    (hN : RetardedPresentation (mixedExposureShearMeasure S x a b δ hx hδ hg) M
      (MixedInverse.physicalInertia (mixedExposureShearMeasure S x a b δ hx hδ hg) M) N)
    (hSupp : N.restrict (Ioi (4*lowest S x))=N) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    let g := fun s=>tidalCoupling F s (fixedLip p M lo s)
    (∀ k : ℕ, k≤2 → Integrable (fun s : ℝ=>s^k*g s) N) ∧
      Integrable (fun s=>g s^2) N := by
  intro Q F p lo g
  let n := halfDensity p M lo
  let v := (volume : Measure ℝ).restrict (Ioi lo)
  have nM : Measurable n := halfDensity_measurable p
    (actualClampedDensity_measurable S x a b).ennreal_toReal M lo
  have D : N=v.withDensity (fun s=>ENNReal.ofReal (n s)) := hSupp.symm.trans
    (actual_released_halfLine S M x a b δ hM hx ha hb hδ hg hv hd N hN)
  have hn : ∀ᵐ s ∂v, 0≤n s :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (fun s hs=>
      (actual_halfDensity_pos S M x a b δ s hM hx ha hb hδ hg hv hd hs).le)
  have H := original_actual_cut_moments_absolute S M x a b δ hM hx ha hb hδ hg hv hd
  rw [D]
  have iiff {f : ℝ→ℝ} : Integrable f (v.withDensity (fun s=>ENNReal.ofReal (n s))) ↔
      Integrable (fun s=>f s*(ENNReal.ofReal (n s)).toReal) v :=
    integrable_withDensity_iff (ENNReal.measurable_ofReal.comp nM)
      (ae_of_all _ fun s=>ENNReal.ofReal_lt_top)
  refine ⟨?_,?_⟩
  · intro k hk
    apply iiff.mpr
    refine (((H.1 k hk).integrableOn : IntegrableOn (fun s=>s^k*actualSignedCutWeight S F M x a b s) (Ioi lo))).congr ?_
    filter_upwards [hn] with s h
    rw [ENNReal.toReal_ofReal h]
    change s^k*(g s*n s) = (s^k*g s)*n s
    ring
  · apply iiff.mpr
    refine ((H.2.integrableOn : IntegrableOn (squareCutWeight S F M x a b) (Ioi lo))).congr ?_
    filter_upwards [hn] with s h
    rw [ENNReal.toReal_ofReal h]
    change g s*(g s*n s)=g s^2*n s
    ring

/-- Apply the absolute moment result to the actual uniquely determined model,
without taking the released measure or its support as an extra input. -/
theorem original_unique_actual_cubic_moment_model (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ m : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S))
    (hm : 0<m) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    let g := fun s=>tidalCoupling F s (fixedLip p M lo s)
    ∃! N : Measure ℝ, RetardedPresentation Q M F N ∧ N.restrict (Ioi lo)=N ∧
      (∀ k : ℕ, k≤2 → Integrable (fun s : ℝ=>s^k*g s) N) ∧ Integrable (fun s=>g s^2) N := by
  intro Q F p lo g
  obtain ⟨_,⟨N,⟨hN,_,_,hS,_⟩,_⟩⟩ :=
    SAQG.Release.ActualReleasedSpectrumDensity.unique_actual_released_spectrum_globally_has_density
      S B M x a b δ m hM hx ha hb hδ hg hv hd hm
  exact ⟨N,⟨hN,hS,original_actual_released_cubic_moments_finite S M x a b δ
    hM hx ha hb hδ hg hv hd N hN hS⟩,fun J hJ=>retarded_presentation_unique Q M F J N hJ.1 hN⟩

#print axioms original_actual_released_cubic_moments_finite
#print axioms original_unique_actual_cubic_moment_model
end SAQG.Release.Section33
