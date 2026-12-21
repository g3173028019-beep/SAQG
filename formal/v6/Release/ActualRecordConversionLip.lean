import Release.HalfLineOptical
import Release.ActualRecordInverseCalibration

/-! The genuine outgoing entry of the conversion pencil has the same
lower lip as the already measured retarded release. No independent
Poisson regularity assumption on the released density is needed. -/
namespace SAQG.Release.ActualRecordConversionLip
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.MeasuredTimelike
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.ActualInverseMoments SAQG.Release.InverseMoments
open SAQG.Release.HalfLineOptical
open Filter Set MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1800000

def recordA (ν : Measure ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  (τ:ℂ) * (∫ t : ℝ, ((t:ℂ)+z)⁻¹ ∂ν)
def recordT (ν : Measure ℝ) (τ η χ : ℝ) (z : ℂ) : ℂ :=
  (η:ℂ)^2*(τ:ℂ)*(1-recordA ν τ z)-(χ:ℂ)*z

theorem recordA_same_retarded_inverse (Q : PositiveShearMeasure) (M F τ : ℝ)
    (N : Measure ℝ) (hF : 0<F) (h : RetardedPresentation Q M F N)
    (z : ℂ) (hz : z ∈ retardedDomain) :
    recordA (ENNReal.ofReal F • N) τ z =
      (τ:ℂ) * ((F:ℂ)*(clampedComplex Q M z)⁻¹-z⁻¹) := by
  have hF' : (F:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hF.ne'
  unfold recordA
  rw [integral_smul_measure,ENNReal.toReal_ofReal hF.le]
  change (τ:ℂ)*((F:ℂ)*(∫ t : ℝ, ((t:ℂ)+z)⁻¹ ∂N)) = _
  have hPole : (F:ℂ)*(((F:ℂ)*z)⁻¹)=z⁻¹ := by
    rw [mul_inv_rev,←mul_assoc,mul_comm (F:ℂ) z⁻¹,mul_assoc,mul_inv_cancel₀ hF',mul_one]
  rw [(h.2 z hz).2,mul_add,hPole]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem measured_recordT_lower_lip (S : SpectralPort ι)
    (M x a b δ s η χ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (hv : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S))
    (hs : 4*lowest S x<s) (N : Measure ℝ) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let τ := 1/moment P 0 0
    let ν := ENNReal.ofReal F • N
    let K := fixedLip (clampedRepresentative S x a b) M (4*lowest S x) s
    let z₀ : ℂ := -(s:ℂ)
    let T := (η:ℂ)^2*(τ:ℂ)*(1-(τ:ℂ)*((F:ℂ)*K⁻¹-z₀⁻¹))-(χ:ℂ)*z₀
    RetardedPresentation Q M F N →
      Tendsto (fun ε : ℝ => recordT ν τ η χ (Boundary.denominator s ε 0))
        (𝓝[>] (0:ℝ)) (𝓝 T) ∧
      -T.im = Real.pi*η^2*τ^2*(F*halfDensity (clampedRepresentative S x a b) M (4*lowest S x) s) := by
  intro Q F P τ ν K z₀ T hN
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ
    hM hx ha hb hδ hg).1
  have hs0 : 0<s := by
    have g0 : 0<lowest S x := by
      rw [lowest_eq S x hx]
      exact (loadedPort S x hx).positive _
    linarith
  have hz0 : z₀≠0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hs0.ne')
  obtain ⟨hLim,hK⟩ := actual_fixed_lip S M x a b δ s hM hx ha hb hδ hg hv hd hs
  have hz : Tendsto (fun ε : ℝ => Boundary.denominator s ε 0) (𝓝[>] (0:ℝ)) (𝓝 z₀) := by
    have hc : Continuous (fun ε : ℝ => Boundary.denominator s ε 0) := by
      unfold Boundary.denominator
      fun_prop
    have H := hc.continuousAt (x:=0)
    simpa [Boundary.denominator,z₀] using H.tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      recordA ν τ (Boundary.denominator s ε 0) =
        (τ:ℂ)*((F:ℂ)*(clampedComplex Q M (Boundary.denominator s ε 0))⁻¹ -
          (Boundary.denominator s ε 0)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε
    refine recordA_same_retarded_inverse Q M F τ N hF hN _ (Or.inr ?_)
    simpa [Boundary.denominator,Complex.mul_im,Complex.mul_re] using neg_neg_of_pos (mem_Ioi.mp hε)
  have hA := ((hLim.inv₀ hK).const_mul (F:ℂ)).sub (hz.inv₀ hz0)
  refine ⟨?_,?_⟩
  · have hA' := (hA.const_mul (τ:ℂ)).congr' (Filter.Eventually.mono he (fun _ e => e.symm))
    change Tendsto (fun ε : ℝ => recordA ν τ (Boundary.denominator s ε 0)) _ _ at hA'
    exact (((tendsto_const_nhds (x:=(1:ℂ))).sub hA').const_mul
      ((η:ℂ)^2*(τ:ℂ))).sub (hz.const_mul (χ:ℂ))
  · have hn : Complex.normSq K ≠ 0 := by simpa [Complex.normSq_eq_zero] using hK
    have hzI : z₀.im=0 := by simp [z₀]
    have hzJ : (z₀⁻¹).im=0 := by simp [Complex.inv_im,hzI]
    rw [halfDensity,ite_eq_left hs]
    change -T.im = Real.pi*η^2*τ^2*(F*opticalOfLip K)
    unfold T
    simp only [opticalOfLip,Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.mul_re,
      Complex.ofReal_im,Complex.ofReal_re,Complex.inv_im,zero_mul,mul_zero,zero_add,
      add_zero,sub_zero,neg_zero,pow_two,hzI,hzJ]
    field_simp [hn,Real.pi_ne_zero]
    <;> ring

#print axioms recordA_same_retarded_inverse
#print axioms measured_recordT_lower_lip
end
end SAQG.Release.ActualRecordConversionLip
