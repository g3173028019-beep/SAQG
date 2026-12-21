import Release.Section33ActualElasticGrowth

/-! The proposed positive spin-two formation coefficient decays on
the exact same physical branch whose real partial wave grows. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
open Set Filter MeasureTheory Complex
open scoped Topology ENNReal
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.RecordBandOptics
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.HighEnergyPV

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_actual_elastic_formation_tends_zero (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let w := squareCutWeight S F M x a b
    Tendsto (fun s=>Real.pi*s^6/(12*F^2)*w s) atTop (𝓝 0) := by
  intro Q F w
  let lo := 4*lowest S x
  let p := clampedRepresentative S x a b
  let U := MixedKernelLog.ceilingMass S (x+a+b)
  let K := fullLip Q (actualSamples S x a b) U M
  let n := fun s=>highClampedAbsorption S M x a b s/(2*Real.pi*Complex.normSq (K s))
  have T := (original_actual_measured_cubic_tidal_tail S M x a b δ 1 hM hx ha hb hδ hg (by norm_num)).2
  refine T.congr' ?_
  filter_upwards [eventually_gt_atTop lo,eventually_gt_atTop (16*U)] with s hs hs'
  obtain ⟨Kmatch,Nmatch⟩ := actual_fixed_cut_matches_high S M x a b δ s hM hx ha hb hδ hg hv hd hs hs'
  have HK : fixedLip p M lo s=K s := Kmatch
  have HN : halfDensity p M lo s=n s := Nmatch
  change Real.pi*s^6/(12*F^2)*(tidalCoupling F s (K s))^2*n s =
    Real.pi*s^6/(12*F^2)*(tidalCoupling F s (fixedLip p M lo s) *
      (tidalCoupling F s (fixedLip p M lo s)*halfDensity p M lo s))
  rw [HK,HN]
  ring

theorem elastic_spin_two_imaginary_coefficient (w : ℝ→ℝ) (F s : ℝ) :
    (spinTwo w F s).im =
      (Real.pi*s^6/(12*F^2)*w s)/(160*Real.pi) := by
  unfold spinTwo
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,
    Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_mul,zero_add,add_zero]
  by_cases H : F=0
  · simp [H]
  · field_simp [H,Real.pi_ne_zero]
    ring

#print axioms original_actual_elastic_formation_tends_zero
#print axioms elastic_spin_two_imaginary_coefficient
end SAQG.Release.Section33
