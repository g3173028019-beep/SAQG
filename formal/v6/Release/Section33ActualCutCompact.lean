import Release.Section33ActualCutMatch
import Release.MovingPrincipalValue

/-! The fixed-cut expression uses a vanishing window at its edge, but
the true clamped boundary extends continuously on every compact physical
interval by exchanging that window for a positive fixed radius. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Set Filter MeasureTheory Complex
open scoped ENNReal Topology
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.RecordBandOptics
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredAllTimelike
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.MovingPrincipalValue

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_actual_clamped_compact_cut_continuous (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) :
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    let r := lo/8
    ContinuousOn (fun s=>pairLipValue p M s r) (Ici lo) ∧
      ∀ s∈Ioi lo, pairLipValue p M s r=fixedLip p M lo s := by
  intro p lo r
  let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
  let w := weightedSpectralDensity p
  have hlo : 0<lo := by
    unfold lo
    rw [lowest_eq S x hx]
    positivity [(loadedPort S x hx).positive (firstIndex S x hx)]
  have hr : 0<r := by unfold r; positivity
  have left (s : ℝ) (hs : lo≤s) : 0<s-2*r := by unfold r; linarith
  have hpM : Measurable p := (actualClampedDensity_measurable S x a b).ennreal_toReal
  have hp : p =ᵐ[volume] spectralDensity Q := actual_mixed_density_representative S x a b δ hx hδ hg
  have hwM : Measurable w := measurable_id.mul hpM
  have hwT := weightedSpectralDensity_integrable_tail Q p hp
  refine ⟨?_,?_⟩
  · intro s hs
    obtain ⟨L,hL⟩ := (MeasuredFullOptical.actual_measured_weighted_regular S x a b hx ha hb hv hd
      (s-2*r) (s+2*r) (left s hs)).2
    have hwn : ContinuousAt w s := by
      apply (hL.continuousOn s ⟨by linarith,by linarith⟩).continuousAt
      exact Icc_mem_nhds (by linarith) (by linarith)
    have hPV := principalValue_continuousAt w s r hr hwM L hL hwT
    have hC1 : ContinuousAt (fun s : ℝ => (PrincipalValue.principalValue w s r:ℂ)) s :=
      Complex.continuous_ofReal.continuousAt.comp hPV
    have hC2 : ContinuousAt (fun s : ℝ => (↑(Real.pi*w s):ℂ)*Complex.I) s :=
      (Complex.continuous_ofReal.continuousAt.comp (hwn.const_mul Real.pi)).mul_const Complex.I
    have hC3 : ContinuousAt (fun s : ℝ => (-(s:ℂ))*((M/(32*Real.pi^2):ℝ):ℂ)) s := by fun_prop
    exact (show ContinuousAt (fun s : ℝ => pairLipValue p M s r) s from
      hC3.mul (hC1.add hC2)).continuousWithinAt
  · intro s hs
    have Hs : lo<s := hs
    have rP : 0<s-r := by linarith only [left s Hs.le,hr]
    exact tendsto_nhds_unique (actual_lip_at_radius S M x a b δ s r hx ha hb hδ hg hv hd hr rP)
      (actual_fixed_lip S M x a b δ s hM hx ha hb hδ hg hv hd hs).1

def squareCutWeight (S : SpectralPort ι) (F M x a b s : ℝ) : ℝ :=
  tidalCoupling F s (fixedLip (clampedRepresentative S x a b) M (4*lowest S x) s)*
    actualSignedCutWeight S F M x a b s

theorem actual_cut_combination_zero_below (S : SpectralPort ι) (F M x a b s : ℝ)
    (hs : s≤4*lowest S x) :
    actualSignedCutWeight S F M x a b s=0 ∧ squareCutWeight S F M x a b s=0 := by
  simp [squareCutWeight,actualSignedCutWeight,halfDensity,not_lt.mpr hs]

theorem actual_squareCutWeight_measurable (S : SpectralPort ι) (F M x a b : ℝ) :
    Measurable (squareCutWeight S F M x a b) :=
  (actualCutCoupling_measurable S F M x a b).mul (actualSignedCutWeight_measurable S F M x a b)

#print axioms original_actual_clamped_compact_cut_continuous
#print axioms actual_cut_combination_zero_below
#print axioms actual_squareCutWeight_measurable
end SAQG.Release.Section33
