import Release.Section33ActualUnsubtractedCubic

/-! The original unsubtracted cubic representation on the unique
released continuum of the actual fixed preparation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Set Filter MeasureTheory Complex
open scoped Topology
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.RecordBandOptics SAQG.Release.HalfLineOptical
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.ActualInverseMoments SAQG.Release.ReleasedMeasureUnique
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_unique_actual_unsubtracted_cubic_model (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ m : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) (hm : 0<m) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    let g := fun s=>tidalCoupling F s (fixedLip p M lo s)
    ∃! N : Measure ℝ, RetardedPresentation Q M F N ∧ N.restrict (Ioi lo)=N ∧
      (∀ k : ℕ, k≤2 → Integrable (fun y : ℝ=>y^k*g y) N) ∧ Integrable (fun y=>g y^2) N ∧
      (∀ z : ℂ, z.im<0 → signedComplexResolvent N g z=normalizedCubicDrive P z) ∧
      (∀ z : ℝ, 0≤z → signedResolvent N g z= -3*(cubicEuclideanU P z)^3) ∧
      (∫ y,g y ∂N)=0 ∧ (∫ y,y*g y ∂N)=0 ∧ (∫ y,y^2*g y ∂N)= -3 := by
  intro Q F P p lo g
  obtain ⟨N,⟨ret,supp,Mom,Sq⟩,_⟩ :=
    original_unique_actual_cubic_moment_model S B M x a b δ m hM hx ha hb hδ hg hv hd hm
  exact ⟨N,⟨ret,supp,Mom,Sq,original_actual_unsubtracted_signed_cubic S M x a b δ
    hM hx ha hb hδ hg hv hd N ret supp⟩,fun J hJ=>retarded_presentation_unique Q M F J N hJ.1 ret⟩

#print axioms original_unique_actual_unsubtracted_cubic_model
end SAQG.Release.Section33
