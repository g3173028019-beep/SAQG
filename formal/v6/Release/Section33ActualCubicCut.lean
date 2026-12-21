import Release.Section33ActualComplexNormalization

/-! The actual generalized discontinuity of the cubic law on the
same independently certified physical released continuum. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Set Filter MeasureTheory Complex
open scoped ENNReal Topology
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.ActualInverseMoments SAQG.Release.HalfLineOptical
open SAQG.Release.RecordBandOptics SAQG.Release.MeasuredTimelike
open SAQG.Release.MeasuredOpticalFromRegularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def actualSignedCutWeight (S : SpectralPort ι) (F M x a b s : ℝ) : ℝ :=
  let p := clampedRepresentative S x a b
  let lo := 4*lowest S x
  tidalCoupling F s (fixedLip p M lo s)*halfDensity p M lo s

theorem original_actual_cubic_signed_cut_at_physical_lip
    (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S))
    (hs : 4*lowest S x<s) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    let K := fixedLip p M lo s
    Tendsto (fun ε : ℝ=>(normalizedCubicDrive P (Boundary.denominator s ε 0)).im)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.pi*actualSignedCutWeight S F M x a b s)) ∧
      actualSignedCutWeight S F M x a b s= -3*((uLip F s K)^3).im/Real.pi := by
  intro Q F P p lo K
  have f0 : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hδ hg).1
  have hQ : Q.mu univ≠0 := by
    intro ee
    unfold F MixedInverse.physicalInertia at f0
    simp [Measure.real_def,ee] at f0
  have lo0 : 0<lo := by
    unfold lo
    rw [lowest_eq S x hx]
    exact mul_pos (by norm_num) ((loadedPort S x hx).positive _)
  have s0 : 0<s := lo0.trans hs
  have H := actual_fixed_lip S M x a b δ s hM hx ha hb hδ hg hv hd hs
  have N0 : 0<halfDensity p M lo s :=
    actual_halfDensity_pos S M x a b δ s hM hx ha hb hδ hg hv hd hs
  have cut : halfDensity p M lo s=opticalOfLip K := by
    unfold halfDensity
    rw [ite_eq_left hs]
  have g := cubic_coupling_readout F s K f0 s0 H.2 (cut ▸ N0)
  have e : actualSignedCutWeight S F M x a b s= -3*((uLip F s K)^3).im/Real.pi := by
    unfold actualSignedCutWeight
    change tidalCoupling F s K*halfDensity p M lo s=_
    rw [g,cut]
    field_simp [Real.pi_ne_zero,(lt_of_lt_of_eq N0 cut).ne']
  refine ⟨?_,e⟩
  let z := fun ε : ℝ=>Boundary.denominator s ε 0
  have zLim : Tendsto z (𝓝[>] (0:ℝ)) (𝓝 (-(s:ℂ))) := by
    have v : ContinuousAt z (0:ℝ) := by unfold z Boundary.denominator; fun_prop
    have z0 : z 0 = -(s:ℂ) := by simp [z,Boundary.denominator]
    rw [← z0]
    exact v.tendsto.mono_left nhdsWithin_le_nhds
  have F0 : (F:ℂ)≠0 := by exact_mod_cast f0.ne'
  have S0 : (-(s:ℂ))≠0 := neg_ne_zero.mpr (by exact_mod_cast s0.ne')
  have un : Tendsto (fun ε : ℝ=>(1-clampedComplex Q M (z ε)/((F:ℂ)*z ε))/(z ε))
      (𝓝[>] (0:ℝ)) (𝓝 (uLip F s K)) :=
    (tendsto_const_nhds.sub (H.1.div (zLim.const_mul (F:ℂ)) (mul_ne_zero F0 S0))).div zLim S0
  have base : Tendsto (fun ε : ℝ=>signedComplexResolvent P (fun _=>1) (z ε))
      (𝓝[>] (0:ℝ)) (𝓝 (uLip F s K)) := by
    apply un.congr'
    filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),0<ε from self_mem_nhdsWithin] with ε εp
    have hZ : (z ε).im<0 := by simp [z,Boundary.denominator,Complex.mul_im,εp]
    rw [←div_div]
    exact original_actual_normalized_clamped_complex_U Q M hM hQ (z ε) hZ
  have Hc := (Complex.continuous_im.continuousAt.tendsto.comp ((base.pow 3).const_mul (-3:ℂ)))
  change Tendsto (fun ε=>(normalizedCubicDrive P (z ε)).im) _ _ at Hc
  have mE : (-3*(uLip F s K)^3).im=Real.pi*actualSignedCutWeight S F M x a b s := by
    rw [e]
    rw [Complex.mul_im]
    norm_num
    field_simp [Real.pi_ne_zero]
  rwa [mE] at Hc

#print axioms original_actual_cubic_signed_cut_at_physical_lip
end SAQG.Release.Section33
