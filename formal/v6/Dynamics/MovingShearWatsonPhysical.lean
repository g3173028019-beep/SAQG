import Dynamics.MovingShearWatsonCompact
import Dynamics.MovingShearPhysicalCarrier

/-! The original §30 (pw:time), only the resolved clamped absorption
cut on the true printed first interval; not the free-release spectrum
nor an assertion about all unresolved later thresholds. -/
noncomputable section
namespace SAQG.Full.Dynamics.Section30.Watson
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio SAQG.Full.Dynamics.Section16PoleOnset
open SAQG.Full.Dynamics.MovingShearGapChart SAQG.Full.Dynamics.MovingShearOpticalRegularity
open SAQG.Full.Dynamics.MovingShearCentred
open SAQG.Full.Dynamics.MovingShearFirstOptical SAQG.Full.Dynamics.MovingShearPhysicalWindowTime
open SAQG.Full.Dynamics.MovingShearSmoothDivision SAQG.Release.MeasuredFirstBranch
open SAQG.Release.FirstBandProfile
open SAQG.Full.Dynamics.MovingShearTimeCutoff SAQG.Full.Dynamics.MovingShearTimeLeadSlope
open MeasureTheory Set Filter Asymptotics
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_retarded_cut_phase_and_deficit
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M x a b η freq U₀ U : ℝ) (χ : ℝ → ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hη : 0<η)
    (hg : ∀ i, η≤S.mass i^2) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S))
    (hfreq : 0<freq) (he : freq^2=edge S x) (hU₀ : 0<U₀) (hU : U₀<U)
    (hBefore : frequency freq U<window S B x a b hx)
    (hχ : ContDiff ℝ ∞ χ) (hCut : ∀ s≥frequency freq U₀, χ s=0) (hNear : χ (freq^2)=1) :
    let lo := edge S x
    let hi := window S B x a b hx
    let massQ := mixedExposureShearMeasure S x a b η hx hη hg
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (density R lo) (spectralDensity massQ)
    let ρ := clampedPairAbsorption p M
    let ρp := poleTraceDensity S M x a b hx ha.le hb.le
    let q := chartWeight S B x
    let q' := -2*q*higherReturn S x hx 0
    ((fun T : ℝ => (∫ s in Ioo lo hi, spectralIntegrand χ ρ T s) -
      ((-M)/(192*Real.pi^2))*Real.Gamma (5/2)*(2*freq/T)^((5:ℝ)/2)*
        Real.sin (freq*T+5*Real.pi/4)) =O[atTop] (fun T : ℝ => T^(-(7/2):ℝ))) ∧
    ((fun T : ℝ => (∫ s in Ioo lo hi, spectralIntegrand χ (fun s => ρ s-ρp s) T s) -
      ((-M)/(192*Real.pi^2))*(q'/(10*q^2))*Real.Gamma (7/2)*(2*freq/T)^((7:ℝ)/2)*
        Real.sin (freq*T+7*Real.pi/4)) =O[atTop] (fun T : ℝ => T^(-(9/2):ℝ))) := by
  intro lo hi massQ R p ρ ρp q q'
  let P := normalizedProfile S B x hx
  let G := pairPart P χ M freq
  let H := differencePart P χ M freq
  have core (T : ℝ) := original_compact_pair_and_difference_time_transforms
    S B M x a b η freq U₀ U T χ hM hx ha hb hη hg hw hd hfreq he hU₀ hU hBefore hχ hCut
  have hc := core 0
  have gHo : ∀ n : ℕ, ContDiffOn ℝ n G (Ici 0) := fun n => (hc.2.1 n).1
  have hHo : ∀ n : ℕ, ContDiffOn ℝ n H (Ici 0) := fun n => (hc.2.1 n).2
  have gz : ∀ x≥U, G x=0 := fun x hx => (hc.1 x hx).1
  have hz : ∀ x≥U, H x=0 := fun x hx => (hc.1 x hx).2
  have gA := smooth_right_compact_sine_asymptotic 2 freq U G gHo gz
  have hA := smooth_right_compact_sine_asymptotic 3 freq U H hHo hz
  have p0 : P 0=1 := actual_normalized_profile_at_zero S B x hx hw hd
  have hP := original_normalized_profile_actual_derivative S B M x a b η hM hx ha hb hη hg hw hd
  have hPd : deriv P 0=q'/(10*q^2) := hP.deriv
  have co := original_time_amplitude_edge_normalization P χ M freq hfreq hNear p0
  have g0 : G 0= -M/(192*Real.pi^2)*(2*freq)^((5:ℝ)/2) := co.1
  have h0 : H 0= -M/(192*Real.pi^2)*(2*freq)^((7:ℝ)/2)*(q'/(10*q^2)) :=
    co.2.trans (by rw [hPd])
  have expA : ((2:ℕ):ℝ)-1/2=3/2 := by norm_num
  have expB : ((3:ℕ):ℝ)-1/2=5/2 := by norm_num
  have decA : -((2:ℕ):ℝ)-1/2= -(5/2:ℝ) := by norm_num
  have decB : -((3:ℕ):ℝ)-1/2= -(7/2:ℝ) := by norm_num
  have remA : -((2:ℕ):ℝ)-3/2= -(7/2:ℝ) := by norm_num
  have remB : -((3:ℕ):ℝ)-3/2= -(9/2:ℝ) := by norm_num
  rw [expA,decA,remA,five_halves_readout.2,g0] at gA
  rw [expB,decB,remB,seven_halves_readout.2,h0] at hA
  constructor
  · refine gA.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    have hEq : (∫ s in Ioo lo hi, spectralIntegrand χ ρ T s) =
        ∫ u in Ioi (0:ℝ), u^((3:ℝ)/2)*G u*Real.sin ((freq+u)*T) := (core T).2.2.1
    have hPow : (2*freq/T)^((5:ℝ)/2) =
        (2*freq)^((5:ℝ)/2)*T^(-(5/2):ℝ) := by
      rw [Real.div_rpow (by positivity) hT.le,Real.rpow_neg hT.le,div_eq_mul_inv]
    rw [hEq,hPow,← five_halves_readout.1]
    ring
  · refine hA.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    have hEq : (∫ s in Ioo lo hi, spectralIntegrand χ (fun s => ρ s-ρp s) T s) =
        ∫ u in Ioi (0:ℝ), u^((5:ℝ)/2)*H u*Real.sin ((freq+u)*T) := (core T).2.2.2
    have hPow : (2*freq/T)^((7:ℝ)/2) =
        (2*freq)^((7:ℝ)/2)*T^(-(7/2):ℝ) := by
      rw [Real.div_rpow (by positivity) hT.le,Real.rpow_neg hT.le,div_eq_mul_inv]
    rw [hEq,hPow,← seven_halves_readout.1]
    ring

#print axioms original_retarded_cut_phase_and_deficit
end SAQG.Full.Dynamics.Section30.Watson
