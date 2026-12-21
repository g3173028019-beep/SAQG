import Release.Section33ActualCutMatch
import Release.Section33ActualTidalTail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The signed and positive cubic densities use the same physical fixed
cut and its unique high-energy determination. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set Filter MeasureTheory Complex
open scoped ENNReal Topology
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.RecordBandOptics 
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.ReleasedDensityTail

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_actual_signed_cut_high_coefficient (S : SpectralPort ι) (M x a b δ m : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S))
    (hm : 0<m) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let C := M*a*b/(16*Real.pi^2)
    Tendsto (fun s=>s^4*actualSignedCutWeight S F M x a b s) atTop
      (𝓝 ((-9*C^2/F)*(16*Real.pi^2/(M*a*b)))) := by
  intro Q F C
  let U := MixedKernelLog.ceilingMass S (x+a+b)
  let p := clampedRepresentative S x a b
  let lo := 4*lowest S x
  let K := fullLip Q (actualSamples S x a b) U M
  let N := fun s=>highClampedAbsorption S M x a b s/(2*Real.pi*Complex.normSq (K s))
  have G : Tendsto (fun s=>s^4*tidalCoupling F s (K s)/(Real.log (s/m))^2) atTop (𝓝 (-9*C^2/F)) := (original_actual_measured_cubic_tidal_tail S M x a b δ m hM hx ha hb hδ hg hm).1
  have D : Tendsto (fun s=>(Real.log (s/m))^2 * N s) atTop (𝓝 (16*Real.pi^2/(M*a*b))) := physical_released_density_tail S M x a b δ m hM hx ha hb hδ hg hm
  have A := G.mul D
  refine A.congr' ?_
  filter_upwards [eventually_gt_atTop lo,eventually_gt_atTop (16*U),eventually_gt_atTop m] with s hs Hs ms
  have L : 0<Real.log (s/m) := Real.log_pos ((lt_div_iff₀ hm).2 (by simpa using ms))
  obtain ⟨Kmatch,Nmatch⟩ := actual_fixed_cut_matches_high S M x a b δ s hM hx ha hb hδ hg hv hd hs Hs
  change (s^4*tidalCoupling F s (K s)/(Real.log (s/m))^2)*((Real.log (s/m))^2*N s)=_
  unfold actualSignedCutWeight
  change _ = s^4*(tidalCoupling F s (fixedLip p M lo s)*halfDensity p M lo s)
  rw [show fixedLip p M lo s = K s from Kmatch,show halfDensity p M lo s = N s from Nmatch]
  field_simp [L.ne']

#print axioms original_actual_signed_cut_high_coefficient
end SAQG.Release.Section33
