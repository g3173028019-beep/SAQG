import Release.Section33ActualElasticLip
import Release.Section33ActualElasticFormation

/-! On the independently certified unique spectral model, the literal
lower-lip elastic process has weak formation and an eventual violation
of the disk by its fixed-order real spin-two extrapolation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter MeasureTheory Complex
open scoped Topology
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.RecordBandOptics SAQG.Release.HalfLineOptical SAQG.Release.HighEnergyPV
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.ActualInverseMoments SAQG.Release.ReleasedMeasureUnique
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_actual_fixed_order_spin_two_escapes_disk (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ m : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) (hm : 0<m) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    let g := fun s=>tidalCoupling F s (fixedLip p M lo s)
    let w := squareCutWeight S F M x a b
    ∃! N : Measure ℝ, RetardedPresentation Q M F N ∧ N.restrict (Ioi lo)=N ∧
      (let G₀ := ∫ y,g y^2 ∂N
       (0<G₀) ∧
       (∀ᶠ s : ℝ in atTop, Tendsto (fun ε : ℝ=>
         ((s^6/(1920*Real.pi*F^2):ℝ):ℂ)*
           signedComplexResolvent N (fun y=>g y^2) (Boundary.denominator s ε 0))
         (𝓝[>] (0:ℝ)) (𝓝 (spinTwo w F s))) ∧
       Tendsto (fun s=>Real.pi*s^6/(12*F^2)*w s) atTop (𝓝 0) ∧
       Tendsto (fun s=>(spinTwo w F s).re/s^5) atTop (𝓝 (-G₀/(1920*Real.pi*F^2))) ∧
       (∀ᶠ s : ℝ in atTop, ¬ ‖1+2*I*spinTwo w F s‖≤1)) := by
  intro Q F p lo g w
  obtain ⟨N,⟨ret,supp,_,_⟩,_⟩ := original_unique_actual_cubic_moment_model S B M x a b δ m
    hM hx ha hb hδ hg hv hd hm
  obtain ⟨real,disk⟩ := original_actual_elastic_real_growth S M x a b δ hM hx ha hb hδ hg hv hd N ret supp
  have H := (original_actual_elastic_square_strict S M x a b δ hM hx ha hb hδ hg hv hd N ret supp).2.2
  exact ⟨N,⟨ret,supp,H,original_actual_elastic_lower_lip_readback S M x a b δ hM hx ha hb hδ hg hv hd N ret supp,
    original_actual_elastic_formation_tends_zero S M x a b δ hM hx ha hb hδ hg hv hd,real,disk⟩,
    fun J hJ=>retarded_presentation_unique Q M F J N hJ.1 ret⟩

#print axioms original_actual_fixed_order_spin_two_escapes_disk
end SAQG.Release.Section33
